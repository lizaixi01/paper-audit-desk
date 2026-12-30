import Mathlib
import Audit.A8991

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11078

open Audit.A8991 Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical

-- [REPAIR] L211-226,243,267: the oracle is any fixed measurable maximizer, so expected regret is defined. Uniqueness is assumed only for the mean optimum per L217. Items need not be independent.
-- [REPAIR] L235-252,263-278,307-309: every item is covered as stipulated. Initialization keeps its last observation and then uses count one. If n is shorter we only charge the realized rounds.
-- [REPAIR] L217-226 and L288-293: Fin n encodes n independent vectors, one per round. The theorem also covers the empty horizon, where no decision is made. All logarithms used on positive rounds are ordinary logs.
-- The main estimate first conditions on decisions made from earlier samples. Exponentials with compensator r^2/8 bound the error even for a random number of observations. We sum both tails over possible counts.

noncomputable def ktMu {L : ℕ} (P : Measure (Fin L → ℝ)) (n : ℕ) :
    Measure (Fin n → Fin L → ℝ) := Measure.pi (fun _ => P)

def ktPast {n L : ℕ} {α : Type} (k : ℕ) (X : (Fin n → Fin L → ℝ) → α) : Prop :=
  ∀ u v, (∀ i : Fin n, i.val < k → u i = v i) → X u = X v

noncomputable def ktS {L n : ℕ} (orc : (Fin L → ℝ) → Finset (Fin L))
    (k : ℕ) (v : Fin n → Fin L → ℝ) := ucbSt orc (extW v) k

noncomputable def ktA {L n : ℕ} (orc : (Fin L → ℝ) → Finset (Fin L))
    (k : ℕ) (v : Fin n → Fin L → ℝ) := ucbAct orc (extW v) (k+1)

noncomputable def ktRaw {L : ℕ} (P : Measure (Fin L → ℝ)) (e : Fin L)
    (r : ℝ) (w : Fin L → ℝ) : ℝ :=
  Real.exp (r * (w e - meanW P e) - r^2 / 8)

noncomputable def ktExp {L : ℕ} (P : Measure (Fin L → ℝ)) (e : Fin L)
    (r : ℝ) (s : UCBState L) : ℝ :=
  Real.exp ((s.cnt e:ℝ) * (r * (s.what e - meanW P e) - r^2 / 8))

noncomputable def ktLoss {L n : ℕ} (orc : (Fin L → ℝ) → Finset (Fin L)) (A : Finset (Fin L))
    (k : ℕ) (v : Fin n → Fin L → ℝ) :=
  ret A (extW v (k+1)) - ret (ktA orc k v) (extW v (k+1))

noncomputable def ktH {L n : ℕ} (P : Measure (Fin L → ℝ))
    (orc : (Fin L → ℝ) → Finset (Fin L)) (A : Finset (Fin L)) (k : ℕ) (v : Fin n → Fin L → ℝ) :=
  if ucbMain orc (extW v) (k+1) ∧ Fev P orc A (extW v) n (k+1)
  then gap P A (ktA orc k v) else 0

noncomputable def ktBudget (L K k : ℕ) : ℝ :=
  (if k < L then (K:ℝ) else 0) + (K:ℝ) * L * (2 / (k:ℝ)^2)

theorem ktFactor {L n k : ℕ} {P : Measure (Fin L → ℝ)} [IsProbabilityMeasure P]
    {X : (Fin n → Fin L → ℝ) → ℝ} {Y : (Fin L → ℝ) → ℝ}
    (hk : k < n) (hx : Measurable X) (hp : ktPast k X)
    (hxi : Integrable X (ktMu P n)) (hy : Measurable Y) (hyi : Integrable Y P) :
    Integrable (fun v => X v * Y (v ⟨k,hk⟩)) (ktMu P n) ∧
    (∫ v, X v * Y (v ⟨k,hk⟩) ∂(ktMu P n)) = (∫ v, X v ∂(ktMu P n)) * (∫ w, Y w ∂P) := by
  let j : Fin n := ⟨k,hk⟩
  let S : Set (Fin n) := {i | i.val < k}
  let R : Set (Fin n) := {j}
  let F : (S → Fin L → ℝ) → ℝ :=
    fun a => X (fun i => if hi : i ∈ S then a ⟨i,hi⟩ else 0)
  let H : (R → Fin L → ℝ) → ℝ := fun a => Y (a ⟨j, rfl⟩)
  have hF : Measurable F := by
    unfold F
    apply Measurable.comp hx
    refine Measurable.of_eval (fun i => ?_)
    by_cases hi : i ∈ S
    · simp only [dite_eq_left hi]
      exact measurable_pi_apply _
    · simp only [dite_eq_right hi]
      exact measurable_const
  have hH : Measurable H := hy.comp (measurable_pi_apply _)
  have hX : X = F ∘ (fun a : Fin n → Fin L → ℝ => fun i : S => a i.val) := by
    funext a
    refine hp _ _ (fun i hi => ?_)
    rw [dite_eq_left (show i ∈ S from hi)]
  have hd : Disjoint S R := by
    rw [Set.disjoint_singleton_right]
    exact lt_irrefl k
  have hcoord : iIndepFun (fun i (a : Fin n → Fin L → ℝ) => a i) (ktMu P n) :=
    iIndepFun_pi (μ := fun _ : Fin n => P) (X := fun _ => id) (fun _ => aemeasurable_id)
  have hi : IndepFun X (fun a => Y (a j)) (ktMu P n) := by
    rw [hX]
    exact (hcoord.indepFun_set S R hd (fun i => measurable_pi_apply i)).comp hF hH
  have hY : Integrable (fun a => Y (a j)) (ktMu P n) :=
    integrable_comp_eval (μ := fun _ : Fin n => P) (i := j) hyi
  refine ⟨hi.integrable_mul hxi hY, ?_⟩
  refine (hi.integral_mul_eq_mul_integral hxi.aestronglyMeasurable hY.aestronglyMeasurable).trans ?_
  exact congrArg ((∫ v, X v ∂(ktMu P n)) * ·)
    (integral_comp_eval (μ := fun _ : Fin n => P) (i := j) hyi.aestronglyMeasurable)

theorem ktRawBound {L : ℕ} {P : Measure (Fin L → ℝ)} [IsProbabilityMeasure P]
    (h : ∀ᵐ w ∂P, ∀ e, w e ∈ Set.Icc (0 : ℝ) 1) (e : Fin L) (r : ℝ) :
    Integrable (ktRaw P e r) P ∧ (∫ w, ktRaw P e r w ∂P) ≤ 1 := by
  have hh := hasSubgaussianMGF_of_mem_Icc (X := fun w => w e) (μ := P)
    (measurable_pi_apply e).aemeasurable (h.mono fun w hw => hw e)
  unfold ktRaw
  simp only [meanW, Real.exp_sub]
  refine ⟨(hh.integrable_exp_mul r).div_const _, ?_⟩
  rw [integral_div, div_le_iff₀ (Real.exp_pos _), one_mul]
  refine (hh.mgf_le r).trans ?_
  norm_num
  exact le_of_eq (by ring)

theorem ktState {L n : ℕ} {Θ : Finset (Finset (Fin L))}
    {orc : (Fin L → ℝ) → Finset (Fin L)} (ho : IsOracle Θ orc) (k : ℕ) :
    ktPast (n:=n) k (ktS orc k) ∧ ktPast (n:=n) k (ktA orc k) ∧
    (∀ e, Measurable (fun v : Fin n → Fin L → ℝ => (ktS orc k v).what e)) ∧
    (∀ e, Measurable (fun v : Fin n → Fin L → ℝ => (ktS orc k v).cnt e)) ∧
    (∀ A, MeasurableSet {v : Fin n → Fin L → ℝ | ktA orc k v = A}) ∧
    (∀ e, MeasurableSet {v : Fin n → Fin L → ℝ | e ∈ ktA orc k v}) := by
  have hstep (j : ℕ) (v : Fin n → Fin L → ℝ) :
      ktS orc (j+1) v = ucbUpdate (ktS orc j v) (ktA orc j v) (extW v (j+1)) := by
    simp only [ktS, ktA, ucbAct, Nat.add_sub_cancel, ucbSt]
  have hact (j : ℕ) (v : Fin n → Fin L → ℝ) :
      ktA orc j v = ucbChoose orc (j+1) (ktS orc j v) := by
    simp only [ktA, ktS, ucbAct, Nat.add_sub_cancel]
  have hU (j : ℕ) : ∃ B, ∀ v : Fin n → Fin L → ℝ, (ktS orc j v).unobs = B := by
    induction j with
    | zero => exact ⟨univ, fun _ => rfl⟩
    | succ j ih =>
      obtain ⟨B, hB⟩ := ih
      by_cases hb : B.Nonempty
      · refine ⟨B \ orc (fun e => if e ∈ B then 1 else 0), ?_⟩
        intro v
        simp only [hstep, hact, ucbUpdate, ucbChoose, hB, hb, ite_true]
      · refine ⟨B, ?_⟩
        intro v
        simp only [hstep, ucbUpdate, hB, hb, ite_false]
  have hA (j : ℕ)
      (hm : ∀ e, Measurable (fun v : Fin n → Fin L → ℝ => (ktS orc j v).what e))
      (hc : ∀ e, Measurable (fun v : Fin n → Fin L → ℝ => (ktS orc j v).cnt e)) :
      Measurable (ktA (n:=n) orc j) := by
    obtain ⟨B,hB⟩ := hU j
    rw [show ktA (n:=n) orc j = fun v => ucbChoose orc (j+1) (ktS orc j v) from funext (hact j)]
    by_cases hb : B.Nonempty
    · simp only [ucbChoose, hB, hb, ite_true]
      exact measurable_const
    · simp only [ucbChoose, hB, hb, ite_false]
      have hor : Measurable orc := measurable_to_countable' ho.2
      apply hor.comp
      apply Measurable.of_eval
      intro e
      exact (hm e).add ((measurable_of_countable (confRad (((j+1:ℕ):ℝ) - 1))).comp (hc e))
  have hmem (j : ℕ) (ha : Measurable (ktA (n:=n) orc j)) (e : Fin L) :
      MeasurableSet {v : Fin n → Fin L → ℝ | e ∈ ktA orc j v} :=
    (Set.toFinite {A : Finset (Fin L) | e ∈ A}).measurableSet.preimage ha
  suffices hs : ktPast (n:=n) k (ktS orc k) ∧
      (∀ e, Measurable (fun v : Fin n → Fin L → ℝ => (ktS orc k v).what e)) ∧
      (∀ e, Measurable (fun v : Fin n → Fin L → ℝ => (ktS orc k v).cnt e)) by
    obtain ⟨hp, hm, hc⟩ := hs
    have ha := hA k hm hc
    refine ⟨hp, ?_, hm, hc, fun A => (measurableSet_singleton A).preimage ha, hmem k ha⟩
    intro u v h
    rw [hact, hact, hp u v h]
  induction k with
  | zero =>
    exact ⟨fun _ _ _ => rfl, fun _ => measurable_const, fun _ => measurable_const⟩
  | succ k ih =>
    obtain ⟨hp, hm, hc⟩ := ih
    have ha := hmem k (hA k hm hc)
    obtain ⟨B,hB⟩ := hU k
    have hw (e : Fin L) : Measurable (fun v : Fin n → Fin L → ℝ => extW v (k+1) e) := by
      by_cases hk : k < n
      · simp only [extW, Nat.add_sub_cancel, hk, dite_true]
        exact (measurable_pi_apply e).comp (measurable_pi_apply (⟨k, hk⟩ : Fin n))
      · simp only [extW, Nat.add_sub_cancel, hk, dite_false]
        exact measurable_const
    refine ⟨?_, ?_, ?_⟩
    · intro u v h
      have hp' := hp u v (fun i hi => h i (by omega))
      have he : extW u (k+1) = extW v (k+1) := by
        unfold extW
        split
        · exact h _ (by simp)
        · rfl
      rw [hstep, hstep, hact, hact, hp', he]
    · intro e
      by_cases hb : B.Nonempty
      · simp only [hstep, ucbUpdate, hB, hb, ite_true]
        exact Measurable.ite (ha e) (hw e) (hm e)
      · simp only [hstep, ucbUpdate, hB, hb, ite_false]
        have hn := (measurable_of_countable (fun t : ℕ => (t : ℝ))).comp (hc e)
        exact Measurable.ite (ha e) (((hn.mul (hm e)).add (hw e)).div (hn.add measurable_const))
          (hm e)
    · intro e
      by_cases hb : B.Nonempty
      · simp only [hstep, ucbUpdate, hB, hb, ite_true]
        exact hc e
      · simp only [hstep, ucbUpdate, hB, hb, ite_false]
        exact Measurable.ite (ha e) ((hc e).add measurable_const) (hc e)

noncomputable def ktIPick {L : ℕ} (orc : (Fin L → ℝ) → Finset (Fin L))
    (S : Finset (Fin L)) : Finset (Fin L) :=
  orc (fun e => if e ∈ S then 1 else 0)

noncomputable def ktISet {L : ℕ} (orc : (Fin L → ℝ) → Finset (Fin L)) :
    ℕ → Finset (Fin L)
  | 0 => univ
  | k+1 => ktISet orc k \ ktIPick orc (ktISet orc k)

theorem ktIObs {L : ℕ} (orc : (Fin L → ℝ) → Finset (Fin L))
    (ws : ℕ → Fin L → ℝ) (k : ℕ) : (ucbSt orc ws k).unobs = ktISet orc k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases h : (ktISet orc k).Nonempty
    · simp only [ucbSt, ucbUpdate, ucbChoose, ih, ite_eq_left h, ktISet, ktIPick]
    · have he := Finset.not_nonempty_iff_eq_empty.mp h
      simp [ucbSt, ucbUpdate, ih, ktISet, he]

theorem ktIDec {L : ℕ} {Θ : Finset (Finset (Fin L))}
    {orc : (Fin L → ℝ) → Finset (Fin L)} (ho : IsOracle Θ orc)
    (hc : ∀ e : Fin L, ∃ A ∈ Θ, e ∈ A) (S : Finset (Fin L)) (h : S.Nonempty) :
    (S \ ktIPick orc S).card < S.card := by
  obtain ⟨e, he⟩ := h
  obtain ⟨A, hA, heA⟩ := hc e
  let u : Fin L → ℝ := fun f => if f ∈ S then 1 else 0
  have hp : 0 < ret A u := by
    apply Finset.sum_pos'
    · intro f _
      dsimp [u]
      split <;> norm_num
    · exact ⟨e, heA, by simp [u, he]⟩
  have hq := hp.trans_le ((ho.1 u).2 A hA)
  apply Finset.card_lt_card
  refine ⟨Finset.sdiff_subset, fun hsub => hq.ne ?_⟩
  symm
  apply Finset.sum_eq_zero
  intro f hf
  exact ite_eq_right fun hs => (Finset.mem_sdiff.mp (hsub hs)).2 hf

theorem ktICnt {L : ℕ} (orc : (Fin L → ℝ) → Finset (Fin L))
    (ws : ℕ → Fin L → ℝ) (k : ℕ) (e : Fin L) :
    1 ≤ (ucbSt orc ws k).cnt e ∧ (ucbSt orc ws k).cnt e ≤ max 1 k := by
  induction k with
  | zero => simp [ucbSt, initState]
  | succ k ih =>
    have hzero : k = 0 → (ucbSt orc ws k).unobs.Nonempty := by
      rintro rfl
      exact ⟨e, Finset.mem_univ _⟩
    rw [ucbSt, ucbUpdate]
    split
    · dsimp only
      omega
    · next h =>
        have hk : k ≠ 0 := fun hk => h (hzero hk)
        dsimp only
        split <;> omega

theorem ktIWhat {L : ℕ} (orc : (Fin L → ℝ) → Finset (Fin L)) {k : ℕ}
    (hp : ∀ i < k, (ktISet orc i).Nonempty) (e : Fin L) (he : e ∉ ktISet orc k) :
    ∃ i : ℕ, i < k ∧ ∀ ws, (ucbSt orc ws k).what e = ws (i+1) e := by
  induction k with
  | zero => exact (he (Finset.mem_univ _)).elim
  | succ k ih =>
    have h : (ktISet orc k).Nonempty := hp k (Nat.lt_succ_self k)
    have hw (ws : ℕ → Fin L → ℝ) :
        (ucbSt orc ws (k+1)).what e =
          if e ∈ ktIPick orc (ktISet orc k) then ws (k+1) e else (ucbSt orc ws k).what e := by
      simp only [ucbSt, ucbUpdate, ucbChoose, ktIObs, ite_eq_left h, ktIPick]
      rfl
    by_cases ha : e ∈ ktIPick orc (ktISet orc k)
    · exact ⟨k, Nat.lt_succ_self k, fun ws => by rw [hw, ite_eq_left ha]⟩
    · have he' : e ∉ ktISet orc k := fun h' => he (Finset.mem_sdiff.mpr ⟨h', ha⟩)
      obtain ⟨i, hi, hh⟩ := ih (fun j hj => hp j (Nat.lt_succ_of_lt hj)) he'
      exact ⟨i, Nat.lt_succ_of_lt hi, fun ws => by rw [hw, ite_eq_right ha, hh]⟩

theorem ktInit {L : ℕ} {Θ : Finset (Finset (Fin L))}
    {orc : (Fin L → ℝ) → Finset (Fin L)} (ho : IsOracle Θ orc)
    (hc : ∀ e : Fin L, ∃ A ∈ Θ, e ∈ A) :
    ∃ j ≤ L, ∀ (ws : ℕ → Fin L → ℝ) (k : ℕ),
    ((ucbSt orc ws k).unobs = ∅ ↔ j ≤ k) ∧
    (∀ e, 1 ≤ (ucbSt orc ws k).cnt e ∧ (ucbSt orc ws k).cnt e ≤ max 1 k) ∧
    (k ≤ j → ∀ e, (ucbSt orc ws k).cnt e = 1) ∧
    (k = j → ∀ e, ∃ i : ℕ, i < j ∧ ∀ ws', (ucbSt orc ws' j).what e = ws' (i+1) e) := by
  have hmono : Antitone (ktISet orc) := by
    apply antitone_nat_of_succ_le
    intro k
    rw [ktISet]
    exact Finset.sdiff_subset
  have hb (k : ℕ) : (ktISet orc k).card ≤ L - k := by
    induction k with
    | zero => simp [ktISet]
    | succ k ih =>
      by_cases h : (ktISet orc k).Nonempty
      · rw [ktISet]
        have := ktIDec ho hc _ h
        omega
      · simp [ktISet, Finset.not_nonempty_iff_eq_empty.mp h]
  have hL : ktISet orc L = ∅ := Finset.card_eq_zero.mp (by simpa using hb L)
  have hx : ∃ k, ktISet orc k = ∅ := ⟨L, hL⟩
  let j := Nat.find hx
  have hj : ktISet orc j = ∅ := Nat.find_spec hx
  have hp (i) (hi : i < j) : (ktISet orc i).Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (Nat.find_min hx hi)
  refine ⟨j, Nat.find_min' hx hL, ?_⟩
  intro ws k
  refine ⟨?_, ktICnt orc ws k, ?_, ?_⟩
  · rw [ktIObs]
    refine ⟨fun h => Nat.find_min' hx h, fun h => ?_⟩
    have hs := hmono h
    rw [hj] at hs
    exact le_antisymm hs (Finset.empty_subset _)
  · intro hk e
    induction k with
    | zero => rfl
    | succ k ih =>
      have h := hp k hk
      simp only [ucbSt, ucbUpdate, ktIObs, ite_eq_left h]
      exact ih (Nat.le_of_succ_le hk)
  · intro _ e
    exact ktIWhat orc hp e (by simp [hj])

theorem ktPCoord {L : ℕ} {P : Measure (Fin L → ℝ)} [IsProbabilityMeasure P]
    {Θ : Finset (Finset (Fin L))} (hs : IsSemiBandit Θ P) (e : Fin L) :
    Integrable (fun w => w e) P ∧ 0 ≤ meanW P e ∧ meanW P e ≤ 1 := by
  have h := hs.2.2.1.mono (fun w hw => hw e)
  have hi := Integrable.of_mem_Icc 0 1 (measurable_pi_apply e).aemeasurable h
  refine ⟨hi, integral_nonneg_of_ae (h.mono fun w hw => hw.1), ?_⟩
  simpa [meanW] using integral_mono_ae hi (integrable_const (1:ℝ)) (h.mono fun w hw => hw.2)

theorem ktGap {L : ℕ} {P : Measure (Fin L → ℝ)} [IsProbabilityMeasure P]
    {Θ : Finset (Finset (Fin L))} {orc : (Fin L → ℝ) → Finset (Fin L)}
    {A : Finset (Fin L)} (hs : IsSemiBandit Θ P)
    (ha : IsUniqueOpt Θ P A) (ho : IsOracle Θ orc)
    (ws : ℕ → Fin L → ℝ) (k : ℕ) :
    0 ≤ gap P A (ucbAct orc ws (k+1)) ∧ gap P A (ucbAct orc ws (k+1)) ≤ (maxCard Θ:ℝ) := by
  have hm : ucbAct orc ws (k+1) ∈ Θ := by
    unfold ucbAct ucbChoose
    split <;> exact (ho.1 _).1
  unfold gap
  constructor
  · apply sub_nonneg.mpr
    by_cases he : ucbAct orc ws (k+1) = A
    · rw [he]
    · exact (ha.2 _ hm he).le
  · have h0 : 0 ≤ ret (ucbAct orc ws (k+1)) (meanW P) :=
      Finset.sum_nonneg fun e _ => (ktPCoord hs e).2.1
    refine (sub_le_self _ h0).trans ?_
    calc
      ret A (meanW P) ≤ ∑ _e ∈ A, (1:ℝ) := Finset.sum_le_sum fun e _ => (ktPCoord hs e).2.2
      _ = A.card := by simp
      _ ≤ (maxCard Θ:ℝ) := by exact_mod_cast (Finset.le_sup (f := Finset.card) ha.1)

theorem ktPRet {L : ℕ} (A B : Finset (Fin L)) (w : Fin L → ℝ) :
    ret A w - ret B w =
      ∑ e, ((if e ∈ A then (1:ℝ) else 0) - (if e ∈ B then (1:ℝ) else 0)) * w e := by
  simp only [sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
    ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ret]


theorem ktPay {L n k : ℕ} {P : Measure (Fin L → ℝ)} [IsProbabilityMeasure P]
    {Θ : Finset (Finset (Fin L))} {orc : (Fin L → ℝ) → Finset (Fin L)}
    (A : Finset (Fin L)) (hs : IsSemiBandit Θ P)
    (ho : IsOracle Θ orc) (hk : k < n) :
    let X := fun v : Fin n → Fin L → ℝ =>
      ret A (extW v (k+1)) - ret (ktA orc k v) (extW v (k+1))
    let Y := fun v : Fin n → Fin L → ℝ => gap P A (ktA orc k v)
    Integrable X (ktMu P n) ∧ Integrable Y (ktMu P n) ∧
      (∫ v, X v ∂(ktMu P n)) = ∫ v, Y v ∂(ktMu P n) := by
  have : IsProbabilityMeasure (ktMu P n) := by unfold ktMu; infer_instance
  obtain ⟨_,hp,_,_,_,hme⟩ := ktState (n := n) ho k
  let Z (e : Fin L) (v : Fin n → Fin L → ℝ) :=
    (if e ∈ A then (1:ℝ) else 0) - (if e ∈ ktA orc k v then (1:ℝ) else 0)
  have hm (e : Fin L) : Measurable (Z e) :=
    measurable_const.sub (Measurable.ite (hme e) measurable_const measurable_const)
  have hi (e : Fin L) : Integrable (Z e) (ktMu P n) := by
    refine Integrable.of_mem_Icc (-1) 1 (hm e).aemeasurable (ae_of_all _ fun v => ?_)
    unfold Z
    split_ifs <;> norm_num [Set.mem_Icc]
  have hz (e : Fin L) : ktPast k (Z e) := by
    intro u v h
    unfold Z
    rw [hp u v h]
  let X (e : Fin L) (v : Fin n → Fin L → ℝ) := Z e v * v ⟨k,hk⟩ e
  let Y (e : Fin L) (v : Fin n → Fin L → ℝ) := Z e v * meanW P e
  have hfac (e : Fin L) := ktFactor (Y := fun w => w e) hk (hm e) (hz e) (hi e)
    (measurable_pi_apply e) (ktPCoord hs e).1
  have hx (e : Fin L) (_ : e ∈ univ) : Integrable (X e) (ktMu P n) := (hfac e).1
  have hy (e : Fin L) (_ : e ∈ univ) : Integrable (Y e) (ktMu P n) := (hi e).mul_const _
  simp only [gap, ktPRet, extW, Nat.add_sub_cancel, dite_eq_left hk]
  refine ⟨integrable_finsetSum univ hx, integrable_finsetSum univ hy, ?_⟩
  rw [integral_finsetSum univ hx, integral_finsetSum univ hy]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  exact (hfac e).2.trans (integral_mul_const (μ := ktMu P n) (meanW P e) (Z e)).symm

theorem ktGood {L n k : ℕ} {P : Measure (Fin L → ℝ)} [IsProbabilityMeasure P]
    {Θ : Finset (Finset (Fin L))} {orc : (Fin L → ℝ) → Finset (Fin L)}
    {A : Finset (Fin L)} (ha : IsUniqueOpt Θ P A) (ho : IsOracle Θ orc)
    (ws : ℕ → Fin L → ℝ) (hk : k < n) (hkp : 1 ≤ k)
    (hu : (ucbSt orc ws k).unobs = ∅)
    (hc : ∀ e, |(ucbSt orc ws k).what e - meanW P e| ≤ confRad k ((ucbSt orc ws k).cnt e))
    (hg : 0 < gap P A (ucbAct orc ws (k+1))) :
    Fev P orc A ws n (k+1) := by
  let s := ucbSt orc ws k
  let B := ucbAct orc ws (k+1)
  let U (e : Fin L) := s.what e + confRad k (s.cnt e)
  let r (e : Fin L) := U e - meanW P e
  have he : B = orc U := by
    simp [B, ucbAct, ucbChoose, hu, U, s]
  have hor : ret A U ≤ ret B U := by
    rw [he]
    exact (ho.1 U).2 A ha.1
  have hn (e : Fin L) : 0 ≤ r e := by
    dsimp [r, U, s]
    linarith [(abs_le.mp (hc e)).1]
  have hr (e : Fin L) : r e ≤ 2 * confRad n (s.cnt e) := by
    have hl : confRad k (s.cnt e) ≤ confRad n (s.cnt e) := by
      apply Real.sqrt_le_sqrt
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left (Real.log_le_log
        (by exact_mod_cast hkp : (0:ℝ) < k) (by exact_mod_cast hk.le)) (by norm_num)
    dsimp [r, U, s] at hl ⊢
    linarith [(abs_le.mp (hc e)).2]
  have hsub : B ⊆ (B \ A) ∪ A := by
    intro e h
    by_cases he : e ∈ A
    · exact mem_union_right _ he
    · exact mem_union_left _ (mem_sdiff.mpr ⟨h,he⟩)
  have hd : Disjoint (B \ A) A :=
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 h'
  have hsum : (∑ e ∈ B, r e) ≤ (∑ e ∈ B \ A, r e) + ∑ e ∈ A, r e := by
    rw [← sum_union hd]
    exact sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ => hn e)
  have heq (X : Finset (Fin L)) :
      (∑ e ∈ X, r e) = ret X U - ret X (meanW P) := by
    simp only [r, ret, sum_sub_distrib]
  refine ⟨?_, hg⟩
  change ret A (meanW P) - ret B (meanW P) ≤ 2 * ∑ e ∈ B \ A, confRad n (s.cnt e)
  rw [mul_sum]
  exact le_trans (by linarith only [hor, hsum, heq A, heq B])
    (show (∑ e ∈ B \ A, r e) ≤ _ from sum_le_sum fun e _ => hr e)


theorem ktHat {L n k : ℕ} {P : Measure (Fin L → ℝ)} [IsProbabilityMeasure P]
    {Θ : Finset (Finset (Fin L))} {orc : (Fin L → ℝ) → Finset (Fin L)}
    (A : Finset (Fin L)) (ho : IsOracle Θ orc)
    (_hk : k < n)
    (_hu : ∀ ws, (ucbSt orc ws k).unobs = ∅)
    (hi : Integrable (fun v => gap P A (ktA orc k v)) (ktMu P n)) :
    Integrable (fun v => if Fev P orc A (extW v) n (k+1)
      then gap P A (ktA orc k v) else 0) (ktMu P n) := by
  obtain ⟨_, _, _, hcnt, hact, _⟩ := ktState (n:=n) ho k
  have hm : Measurable (ktA (n:=n) orc k) := measurable_to_countable' hact
  have hc : Measurable (fun v : Fin n → Fin L → ℝ => (ktS orc k v).cnt) :=
    Measurable.of_eval hcnt
  let E (p : Finset (Fin L) × (Fin L → ℕ)) : Prop :=
    gap P A p.1 ≤ 2 * ∑ e ∈ p.1 \ A, confRad n (p.2 e) ∧ 0 < gap P A p.1
  have hs : MeasurableSet {v : Fin n → Fin L → ℝ | Fev P orc A (extW v) n (k+1)} := by
    have hr : MeasurableSet {v : Fin n → Fin L → ℝ |
        E (ktA orc k v, (ktS orc k v).cnt)} := by
      rw [measurableSet_setOfPred]
      exact (measurable_of_countable E).comp (hm.prodMk hc)
    simpa only [E, Fev, ktA, ktS, ucbCnt, Nat.add_sub_cancel] using hr
  refine (hi.indicator hs).congr (Eventually.of_forall ?_)
  intro v
  simp only [Set.indicator, Set.mem_ofPred_eq]

theorem ktBad {k : ℕ} (hk : 1 ≤ k) (s : ℕ) (hs : 1 ≤ s) (x : ℝ)
    (hb : confRad k s < |x|) :
    let a := 4 * confRad k s
    1 ≤ 1 / (k:ℝ)^3 *
      (Real.exp ((s:ℝ) * (a*x-a^2/8)) + Real.exp ((s:ℝ) * ((-a)*x-(-a)^2/8))) := by
  intro a
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hs' : 0 < (s:ℝ) := by positivity
  have hp := Real.log_nonneg hk'
  have hsq : (confRad k s)^2 = 1.5 * Real.log k / (s:ℝ) :=
    Real.sq_sqrt (by positivity)
  have ha : 0 ≤ a := by unfold a confRad; positivity
  have he : (k:ℝ)^3 ≤ Real.exp ((s:ℝ) * (a * |x| - a^2/8)) := by
    calc
      (k:ℝ)^3 = Real.exp (Real.log ((k:ℝ)^3)) := (Real.exp_log (by positivity)).symm
      _ = Real.exp ((s:ℝ) * (a * confRad k s - a^2/8)) := by
        rw [Real.log_pow]
        congr 1
        unfold a
        have := (eq_div_iff hs'.ne').mp hsq
        norm_num at *
        nlinarith only [this]
      _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (sub_le_sub (mul_le_mul_of_nonneg_left hb.le ha) le_rfl) hs'.le)
  rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity), one_mul]
  refine he.trans ?_
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [abs_of_nonpos hx, mul_neg, ← neg_mul, ← neg_sq a]
    exact le_add_of_nonneg_left (Real.exp_pos _).le

theorem ktSeries (n : ℕ) : ∑ k ∈ Icc 1 n, (2:ℝ) / (k:ℝ)^2 ≤ Real.pi^2/3 := by
  have h := hasSum_zeta_two.summable.sum_le_tsum (Icc 1 n) (by intros; positivity)
  rw [hasSum_zeta_two.tsum_eq] at h
  calc
    _ = 2 * ∑ k ∈ Icc 1 n, (1:ℝ) / (k:ℝ)^2 := by
      rw [Finset.mul_sum]
      simp only [← mul_div_assoc, mul_one]
    _ ≤ _ := by linarith

theorem ktTShift (n : ℕ) (f : ℕ → ℝ) :
    (∑ k ∈ Icc 1 n, f k) = ∑ k ∈ range n, f (k+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ n + 1), sum_range_succ, ih]

theorem ktTBudget (L K n : ℕ) :
    ∑ k ∈ range n, ktBudget L K k ≤ (Real.pi^2/3+1) * (K:ℝ) * (L:ℝ) := by
  have hi : (∑ k ∈ range n, if k < L then (K:ℝ) else 0) ≤ (L:ℝ) * K := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hsub : ((range n).filter fun k => k < L) ⊆ range L :=
      fun _ hk => mem_range.mpr (mem_filter.mp hk).2
    have hl := Finset.card_le_card hsub
    rw [card_range] at hl
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hl) (by positivity)
  have hs : (∑ k ∈ range n, (2:ℝ) / (k:ℝ)^2) ≤ Real.pi^2/3 := by
    calc
      _ ≤ ∑ k ∈ range (n+1), (2:ℝ) / (k:ℝ)^2 := by
        rw [sum_range_succ]
        exact le_add_of_nonneg_right (by positivity)
      _ ≤ _ := by
        have h := ktSeries n
        rw [ktTShift] at h
        rw [sum_range_succ']
        simpa using h
  simp only [ktBudget, sum_add_distrib, ← mul_sum]
  refine (add_le_add hi (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (K:ℝ)*L))).trans_eq ?_
  ring

theorem ktTotal {L n : ℕ} {P : Measure (Fin L → ℝ)} [IsProbabilityMeasure P]
    (orc : (Fin L → ℝ) → Finset (Fin L)) (A : Finset (Fin L)) (K : ℕ)
    (h : ∀ k < n, Integrable (ktLoss orc A k) (ktMu P n) ∧
      Integrable (ktH P orc A k) (ktMu P n) ∧
      (∫ v, ktLoss orc A k v ∂(ktMu P n)) ≤ (∫ v, ktH P orc A k v ∂(ktMu P n)) + ktBudget L K k) :
    Integrable (fun v => Rhat P orc A (extW v) n) (ktMu P n) ∧
    ucbRegret P orc A n ≤ (∫ v, Rhat P orc A (extW v) n ∂(ktMu P n)) +
      (Real.pi^2/3+1) * (K:ℝ) * (L:ℝ) := by
  have hH (v : Fin n → Fin L → ℝ) :
      Rhat P orc A (extW v) n = ∑ k ∈ range n, ktH P orc A k v := by
    rw [Rhat, ktTShift]
    rfl
  have hR : ucbRegret P orc A n =
      ∫ v, ∑ k ∈ range n, ktLoss orc A k v ∂(ktMu P n) := by
    unfold ucbRegret
    simp only [ktTShift]
    rfl
  have hI (k) (hk : k ∈ range n) := (h k (mem_range.mp hk)).2.1
  have hJ (k) (hk : k ∈ range n) := (h k (mem_range.mp hk)).1
  simp only [hH, hR]
  refine ⟨integrable_finsetSum _ hI, ?_⟩
  rw [integral_finsetSum _ hJ, integral_finsetSum _ hI]
  have hs := Finset.sum_le_sum (s := range n) (fun k hk => (h k (mem_range.mp hk)).2.2)
  rw [sum_add_distrib] at hs
  exact hs.trans (add_le_add le_rfl (ktTBudget L K n))

theorem ktMeasExp {L n : ℕ} {Θ : Finset (Finset (Fin L))}
    {orc : (Fin L → ℝ) → Finset (Fin L)} (ho : IsOracle Θ orc)
    (P : Measure (Fin L → ℝ)) (e : Fin L) (r : ℝ) (k : ℕ) :
    Measurable (fun v : Fin n → Fin L → ℝ => ktExp P e r (ktS orc k v)) := by
  have hm := ktState (n:=n) ho k
  have hw := hm.2.2.1 e
  have hc := hm.2.2.2.1 e
  unfold ktExp
  fun_prop

theorem ktMoment {L n : ℕ} {P : Measure (Fin L → ℝ)} [IsProbabilityMeasure P]
    {Θ : Finset (Finset (Fin L))} {orc : (Fin L → ℝ) → Finset (Fin L)}
    (ho : IsOracle Θ orc) (hs : ∀ᵐ w ∂P, ∀ e, w e ∈ Set.Icc (0 : ℝ) 1)
    (e : Fin L) (r : ℝ) {j : ℕ}
    (hc : ∀ ws, (ucbSt orc ws j).cnt e = 1)
    (hi : ∃ i, i < j ∧ ∀ ws, (ucbSt orc ws j).what e = ws (i+1) e)
    (hu : ∀ ws k, j ≤ k → (ucbSt orc ws k).unobs = ∅)
    (k : ℕ) (hj : j ≤ k) (hk : k ≤ n) :
    Integrable (fun v => ktExp P e r (ktS orc k v)) (ktMu P n) ∧
    (∫ v, ktExp P e r (ktS orc k v) ∂(ktMu P n)) ≤ 1 := by
  have : IsProbabilityMeasure (ktMu P n) := by unfold ktMu; infer_instance
  obtain ⟨hri,hrb⟩ := ktRawBound hs e r
  have hrm : Measurable (ktRaw P e r) := by unfold ktRaw; fun_prop
  induction k, hj using Nat.le_induction with
  | base =>
    obtain ⟨i,hij,hi⟩ := hi
    have hin := hij.trans_le hk
    have he : (fun v : Fin n → Fin L → ℝ => ktExp P e r (ktS orc j v)) =
        fun v => (1:ℝ) * ktRaw P e r (v ⟨i,hin⟩) := by
      funext v
      simp [ktS,ktExp,ktRaw,hc,hi,extW,hin]
    rw [he]
    obtain ⟨hi',he'⟩ := ktFactor (X:=fun _ => 1) hin measurable_const
      (fun _ _ _ => rfl) (integrable_const 1) hrm hri
    exact ⟨hi',he'.trans_le (by simpa using hrb)⟩
  | succ k hj ih =>
    obtain ⟨hi',hb⟩ := ih (by omega)
    have hm := ktState (n:=n) ho k
    let S := {v : Fin n → Fin L → ℝ | e ∈ ktA orc k v}
    have hS : MeasurableSet S := hm.2.2.2.2.2 e
    let X := fun v : Fin n → Fin L → ℝ => ktExp P e r (ktS orc k v)
    have hxp : ktPast k (S.indicator X) := by
      intro v w hw
      simp only [Set.indicator, S, Set.mem_ofPred_eq, X, hm.1 v w hw, hm.2.1 v w hw]
    have hxm : Measurable (S.indicator X) := (ktMeasExp ho P e r k).indicator hS
    have hxi := hi'.indicator hS
    have hxc := hi'.indicator hS.compl
    have hkn : k < n := hk
    obtain ⟨hfi,hfe⟩ := ktFactor hkn hxm hxp hxi hrm hri
    have he : (fun v : Fin n → Fin L → ℝ => ktExp P e r (ktS orc (k+1) v)) =
        fun v => S.indicator X v * ktRaw P e r (v ⟨k,hkn⟩) + Sᶜ.indicator X v := by
      funext v
      have huv := hu (extW v) k hj
      have heW : extW v (k+1) = v ⟨k,hkn⟩ := by simp [extW,hkn]
      by_cases hv : v ∈ S
      · rw [Set.indicator_of_mem hv, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hv),
          add_zero]
        change e ∈ ucbChoose orc (k+1) (ucbSt orc (extW v) k) at hv
        simp only [ktS, ucbSt, ktExp, ktRaw, X, ucbUpdate, huv, Finset.not_nonempty_empty,
          ite_false, hv, ite_true, heW, Nat.cast_add, Nat.cast_one, ← Real.exp_add]
        congr 1
        field_simp
        ring
      · rw [Set.indicator_of_notMem hv, Set.indicator_of_mem (Set.mem_compl hv),
          zero_mul, zero_add]
        change e ∉ ucbChoose orc (k+1) (ucbSt orc (extW v) k) at hv
        simp only [ktS, ucbSt, ktExp, X, ucbUpdate, huv, Finset.not_nonempty_empty, ite_false, hv]
    rw [he]
    refine ⟨hfi.add hxc, ?_⟩
    have hn : 0 ≤ ∫ v, S.indicator X v ∂(ktMu P n) :=
      integral_nonneg (Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le))
    rw [integral_add hfi hxc, hfe]
    refine (add_le_add_left (mul_le_of_le_one_right hn hrb) _).trans ?_
    rw [← integral_add hxi hxc]
    have hadd : (fun v => S.indicator X v + Sᶜ.indicator X v) = X := by
      funext v
      by_cases h : v ∈ S <;> simp [h]
    change (∫ v, S.indicator X v + Sᶜ.indicator X v ∂(ktMu P n)) ≤ _
    rw [hadd]
    exact hb

noncomputable def ktPenalty {L : ℕ} (P : Measure (Fin L → ℝ)) (k : ℕ)
    (s : UCBState L) (e : Fin L) (i : ℕ) : ℝ :=
  let a := 4 * confRad k i
  1/(k:ℝ)^3 * (ktExp P e a s + ktExp P e (-a) s)

noncomputable def ktErr {L : ℕ} (P : Measure (Fin L → ℝ)) (k : ℕ) (s : UCBState L) : ℝ :=
  ∑ e : Fin L, ∑ i ∈ Icc 1 k, ktPenalty P k s e i

theorem ktOne {L k : ℕ} (P : Measure (Fin L → ℝ)) (s : UCBState L) (hk : 1 ≤ k)
    (hc : ∀ e, 1 ≤ s.cnt e ∧ s.cnt e ≤ k)
    (hb : ¬ ∀ e, |s.what e - meanW P e| ≤ confRad k (s.cnt e)) : 1 ≤ ktErr P k s := by
  push Not at hb
  obtain ⟨e,he⟩ := hb
  have hn (e : Fin L) (i : ℕ) : 0 ≤ ktPenalty P k s e i := by
    unfold ktPenalty ktExp
    dsimp only
    positivity
  calc
    _ ≤ ktPenalty P k s e (s.cnt e) := ktBad hk _ (hc e).1 _ he
    _ ≤ ∑ i ∈ Icc 1 k, ktPenalty P k s e i :=
      single_le_sum (fun i _ => hn e i) (mem_Icc.mpr (hc e))
    _ ≤ ktErr P k s :=
      single_le_sum (f := fun j => ∑ i ∈ Icc 1 k, ktPenalty P k s j i)
        (fun j _ => sum_nonneg fun i _ => hn j i) (mem_univ e)

theorem ktSumBound {Ω ι : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℝ) (a : ℝ)
    (h : ∀ i ∈ s, Integrable (f i) μ ∧ (∫ v, f i v ∂μ) ≤ a) :
    Integrable (fun v => ∑ i ∈ s, f i v) μ ∧
    (∫ v, ∑ i ∈ s, f i v ∂μ) ≤ (s.card:ℝ) * a := by
  have hi := fun i hi => (h i hi).1
  refine ⟨integrable_finsetSum s hi, ?_⟩
  rw [integral_finsetSum s hi]
  exact (sum_le_sum (fun i hi => (h i hi).2)).trans_eq (by simp)

theorem ktErrInt {L n k : ℕ} {P : Measure (Fin L → ℝ)} [IsProbabilityMeasure P]
    {orc : (Fin L → ℝ) → Finset (Fin L)} (hk : 1 ≤ k)
    (h : ∀ e r, Integrable (fun v => ktExp P e r (ktS orc k v)) (ktMu P n) ∧
      (∫ v, ktExp P e r (ktS orc k v) ∂(ktMu P n)) ≤ 1) :
    Integrable (fun v => ktErr P k (ktS orc k v)) (ktMu P n) ∧
    (∫ v, ktErr P k (ktS orc k v) ∂(ktMu P n)) ≤ (L:ℝ) * (2 / (k:ℝ)^2) := by
  have hfirst (e : Fin L) (i : ℕ) (_hi : i ∈ Icc 1 k) :
      Integrable (fun v => ktPenalty P k (ktS orc k v) e i) (ktMu P n) ∧
      (∫ v, ktPenalty P k (ktS orc k v) e i ∂(ktMu P n)) ≤ 2/(k:ℝ)^3 := by
    let a := 4 * confRad k i
    obtain ⟨h1,b1⟩ := h e a
    obtain ⟨h2,b2⟩ := h e (-a)
    refine ⟨(h1.add h2).const_mul _, ?_⟩
    unfold ktPenalty
    dsimp only
    rw [integral_const_mul, integral_add h1 h2]
    refine (mul_le_mul_of_nonneg_left (add_le_add b1 b2) (by positivity : 0 ≤ 1/(k:ℝ)^3)).trans_eq ?_
    ring
  have hmid (e : Fin L) (_ : e ∈ univ) :
      Integrable (fun v => ∑ i ∈ Icc 1 k, ktPenalty P k (ktS orc k v) e i) (ktMu P n) ∧
      (∫ v, ∑ i ∈ Icc 1 k, ktPenalty P k (ktS orc k v) e i ∂(ktMu P n)) ≤ 2/(k:ℝ)^2 := by
    obtain ⟨hi,hb⟩ := ktSumBound (Icc 1 k)
      (fun i v => ktPenalty P k (ktS orc k v) e i) _ (hfirst e)
    refine ⟨hi,hb.trans_eq ?_⟩
    rw [Nat.card_Icc, Nat.add_sub_cancel]
    have : (k:ℝ) ≠ 0 := by positivity
    field_simp
  simpa only [ktErr, card_univ, Fintype.card_fin] using
    (ktSumBound univ (fun e v => ∑ i ∈ Icc 1 k, ktPenalty P k (ktS orc k v) e i) _ hmid)

theorem ktBound {L n : ℕ} {P : Measure (Fin L → ℝ)} [IsProbabilityMeasure P]
    {Θ : Finset (Finset (Fin L))} {orc : (Fin L → ℝ) → Finset (Fin L)}
    {A : Finset (Fin L)} (hs : IsSemiBandit Θ P)
    (ha : IsUniqueOpt Θ P A) (ho : IsOracle Θ orc) :
    Integrable (fun v => Rhat P orc A (extW v) n) (ktMu P n) ∧
    ucbRegret P orc A n ≤ (∫ v, Rhat P orc A (extW v) n ∂(ktMu P n)) +
      (Real.pi^2/3+1) * (maxCard Θ:ℝ) * (L:ℝ) := by
  obtain ⟨j,hj,hinit⟩ := ktInit ho hs.2.2.2
  have : IsProbabilityMeasure (ktMu P n) := by unfold ktMu; infer_instance
  apply ktTotal
  intro k hk
  let K := (maxCard Θ:ℝ)
  let Y := fun v : Fin n → Fin L → ℝ => gap P A (ktA orc k v)
  have hK : 0 ≤ K := by unfold K; positivity
  have hin (v : Fin n → Fin L → ℝ) :
      ucbMain orc (extW v) (k+1) ↔ j ≤ k := by
    simpa only [ucbMain,Nat.add_sub_cancel] using (hinit (extW v) k).1
  obtain ⟨hxi,hyi,hpay⟩ := ktPay A hs ho hk
  refine ⟨hxi,?_⟩
  change (∫ v, ktLoss orc A k v ∂(ktMu P n)) = ∫ v, Y v ∂(ktMu P n) at hpay
  rw [hpay]
  have hu : ∀ ws t, j ≤ t → (ucbSt orc ws t).unobs = ∅ :=
    fun ws t ht => (hinit ws t).1.mpr ht
  by_cases hkj : k < j
  · have hh : ktH (n:=n) P orc A k = (fun _ => (0:ℝ)) := by
      funext v
      simp [ktH,hin v,hkj.not_ge]
    rw [hh]
    refine ⟨integrable_const _,?_⟩
    have hb : ∀ v, Y v ≤ K := fun v => (ktGap hs ha ho (extW v) k).2
    have hi := integral_mono hyi (integrable_const K) hb
    rw [integral_const, probReal_univ, one_smul] at hi
    simp only [integral_zero, zero_add, ktBudget, ite_eq_left (hkj.trans_le hj)]
    exact hi.trans (le_add_of_nonneg_right (by positivity))
  have hjk : j ≤ k := by omega
  have hih : Integrable (ktH P orc A k) (ktMu P n) := by
    have h := ktHat A ho hk (fun ws => hu ws k hjk) hyi
    apply h.congr
    exact Eventually.of_forall fun v => by simp [ktH,(hin v).mpr hjk]
  refine ⟨hih,?_⟩
  have hbud : K * (L:ℝ) * (2/(k:ℝ)^2) ≤ ktBudget L (maxCard Θ) k := by
    unfold ktBudget
    exact le_add_of_nonneg_left (by split <;> positivity)
  have htime (e : Fin L) : ∃ i, i < j ∧ ∀ ws, (ucbSt orc ws j).what e = ws (i+1) e :=
    (hinit 0 j).2.2.2 rfl e
  by_cases hkp : 1 ≤ k
  · have hm (e : Fin L) (r : ℝ) := ktMoment ho hs.2.2.1 e r
      (fun ws => (hinit ws j).2.2.1 le_rfl e) (htime e) hu k hjk hk.le
    obtain ⟨hei,heb⟩ := ktErrInt hkp hm
    let E := fun v : Fin n → Fin L → ℝ => ktErr P k (ktS orc k v)
    have hpt (v : Fin n → Fin L → ℝ) : Y v ≤ ktH P orc A k v + K * E v := by
      have hnon : 0 ≤ E v := by
        unfold E ktErr ktPenalty ktExp
        dsimp only
        positivity
      have hg : 0 ≤ Y v ∧ Y v ≤ K := ktGap hs ha ho (extW v) k
      by_cases hg' : 0 < Y v
      · by_cases ht : Fev P orc A (extW v) n (k+1)
        · rw [ktH, ite_eq_left ⟨(hin v).mpr hjk, ht⟩]
          exact le_add_of_nonneg_right (mul_nonneg hK hnon)
        · have hc (e : Fin L) : 1 ≤ (ktS orc k v).cnt e ∧ (ktS orc k v).cnt e ≤ k := by
            simpa only [ktS, max_eq_right hkp] using (hinit (extW v) k).2.1 e
          have he : 1 ≤ E v := ktOne P (ktS orc k v) hkp hc
            (fun hh => ht (ktGood ha ho _ hk hkp (hu _ _ hjk) hh hg'))
          simp only [ktH, ht, and_false, ite_false, zero_add]
          exact hg.2.trans (le_mul_of_one_le_right hK he)
      · have he : Y v = 0 := le_antisymm (not_lt.mp hg') hg.1
        change Y v ≤ (if _ then Y v else 0) + K * E v
        rw [he, ite_self, zero_add]
        exact mul_nonneg hK hnon
    have hh := integral_mono hyi (hih.add (hei.const_mul K)) hpt
    change (∫ v, Y v ∂(ktMu P n)) ≤
      ∫ v, ktH P orc A k v + K * E v ∂(ktMu P n) at hh
    rw [integral_add hih (hei.const_mul K), integral_const_mul] at hh
    refine hh.trans (add_le_add_right ?_ _)
    exact (mul_le_mul_of_nonneg_left heb hK).trans (by rw [← mul_assoc]; exact hbud)
  · have hem (e : Fin L) : False := by
      obtain ⟨i,hi,_⟩ := htime e
      omega
    have heq : Y = ktH P orc A k := by
      funext v
      have hv : ktA orc k v = A := by ext e; exact (hem e).elim
      simp [Y,ktH,hv,gap]
    rw [heq]
    exact le_add_of_nonneg_right (le_trans (by positivity) hbud)

theorem prove_claim_2 : claim_2 := by
  intro L Θ P _ A orc hs ha ho n
  exact (ktBound (n:=n) hs ha ho).2

-- [REPAIR] L347,552 take the common suboptimal gap to be positive as it occurs in a denominator. Outside the optimum, L309,440-446 guarantee a nonempty set of positive gaps for each item.
-- For all five consequences we charge each selected item the positive part left after deducting half its per-item share of the gap. Its observation indices never repeat. Summing the reciprocal square roots gives 24 K log(n) / b.

noncomputable def kuCharge (K n : ℕ) (b : ℝ) (s : ℕ) : ℝ :=
  2 * max (2 * confRad (n:ℝ) s - b / (2 * (K:ℝ))) 0

noncomputable def kuTimes {L : ℕ} (orc : (Fin L → ℝ) → Finset (Fin L))
    (ws : ℕ → Fin L → ℝ) (n : ℕ) (e : Fin L) :=
  (Icc 1 n).filter (fun t => ucbMain orc ws t ∧ e ∈ ucbAct orc ws t)

theorem kuSDelta {x : ℝ} (hx : 0 ≤ x) :
    1 / Real.sqrt (x + 1) + 2 * Real.sqrt x ≤ 2 * Real.sqrt (x + 1) := by
  have h : 0 < x + 1 := by positivity
  rw [← le_sub_iff_add_le, div_le_iff₀ (Real.sqrt_pos.mpr h)]
  nlinarith only [Real.sq_sqrt hx, Real.sq_sqrt h.le, sq_nonneg (Real.sqrt (x+1) - Real.sqrt x)]

theorem kuSRecip (s : Finset ℕ) (hs : ∀ i ∈ s, 1 ≤ i) :
    ∑ i ∈ s, 1 / Real.sqrt (i:ℝ) ≤ 2 * Real.sqrt (s.card:ℝ) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert i s hi ih =>
    have hn : i ∉ s := fun h => (lt_irrefl i) (hi i h)
    have hsub : insert i s ⊆ Icc 1 i := by
      intro j hj
      exact mem_Icc.mpr ⟨hs j hj, (mem_insert.mp hj).elim le_of_eq (fun h => (hi j h).le)⟩
    have hcard : s.card + 1 ≤ i := by
      simpa [card_insert_of_notMem hn] using card_le_card hsub
    rw [sum_insert hn, card_insert_of_notMem hn, Nat.cast_add, Nat.cast_one]
    refine (add_le_add ?_ (ih (fun j hj => hs j (mem_insert_of_mem hj)))).trans
      (kuSDelta (Nat.cast_nonneg s.card))
    exact div_le_div_of_nonneg_left zero_le_one (by positivity)
      (Real.sqrt_le_sqrt (by exact_mod_cast hcard))

theorem kuSQuad (a x : ℝ) {b K : ℝ} (hb : 0 < b) (hK : 0 < K) :
    2 * (a * (2*x) - x^2 * (b / (2*K))) ≤ 4 * a^2 * K / b := by
  field_simp
  nlinarith only [sq_nonneg (2*a*K - b*x)]

theorem kuSum (K n : ℕ) (hK : 0 < K) (b : ℝ) (hb : 0 < b) (s : Finset ℕ)
    (hs : ∀ i ∈ s, 1 ≤ i) :
    ∑ i ∈ s, kuCharge K n b i ≤ (K:ℝ) * (24 / b) * Real.log n := by
  let a := 2 * Real.sqrt (1.5 * Real.log n)
  let c := b / (2 * (K:ℝ))
  let f := fun i : ℕ => a * (1 / Real.sqrt (i:ℝ)) - c
  let t := s.filter (fun i => 0 ≤ f i)
  have he : ∑ i ∈ s, kuCharge K n b i = 2 * ∑ i ∈ t, f i := by
    unfold t
    rw [Finset.sum_filter, Finset.mul_sum]
    refine sum_congr rfl (fun i _ => ?_)
    have hi : 2 * confRad (n:ℝ) i - c = f i := by
      unfold confRad f a
      rw [Real.sqrt_div' _ (Nat.cast_nonneg i)]
      ring
    change 2 * max (2 * confRad (n:ℝ) i - c) 0 = _
    rw [hi]
    by_cases h : 0 ≤ f i
    · rw [max_eq_left h, ite_eq_left h]
    · rw [max_eq_right (le_of_not_ge h), ite_eq_right h]
  have hlog : 0 ≤ Real.log n := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · simp [hn]
    · exact Real.log_nonneg (by exact_mod_cast hn)
  have ha : 0 ≤ a := by unfold a; positivity
  have ha2 : a^2 = 6 * Real.log n := by
    unfold a
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (1.5:ℝ) * Real.log n)]
    ring
  rw [he]
  unfold f
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  calc
    _ ≤ 2 * (a * (2 * Real.sqrt (t.card:ℝ)) - (t.card:ℝ) * c) := by
      have hr := kuSRecip t (fun i hi => hs i (mem_filter.mp hi).1)
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right
        (mul_le_mul_of_nonneg_left hr ha) _) (by norm_num)
    _ ≤ 4 * a^2 * K / b := by
      simpa only [Real.sq_sqrt (Nat.cast_nonneg t.card), c] using
        kuSQuad a (Real.sqrt (t.card:ℝ)) hb (show 0 < (K:ℝ) by exact_mod_cast hK)
    _ = _ := by rw [ha2]; ring

theorem kuInj {L : ℕ} (orc : (Fin L → ℝ) → Finset (Fin L))
    (ws : ℕ → Fin L → ℝ) (n : ℕ) (e : Fin L) :
    (∀ t ∈ kuTimes orc ws n e, 1 ≤ ucbCnt orc ws t e) ∧
    Set.InjOn (fun t => ucbCnt orc ws t e) (kuTimes orc ws n e : Set ℕ) := by
  have hmono : Monotone (fun k => (ucbSt orc ws k).cnt e) := by
    apply monotone_nat_of_le_succ
    intro k
    rw [ucbSt, ucbUpdate]
    split
    · exact le_rfl
    · dsimp only
      split <;> omega
  refine ⟨fun t _ => hmono (Nat.zero_le (t-1)), StrictMonoOn.injOn ?_⟩
  intro t ht u _ htu
  obtain ⟨ht, hm, he⟩ := mem_filter.mp ht
  have ht' := (mem_Icc.mp ht).1
  refine lt_of_lt_of_le ?_ (hmono (show t ≤ u - 1 by omega))
  cases t with
  | zero => omega
  | succ k =>
    change (ucbSt orc ws k).unobs = ∅ at hm
    change e ∈ ucbChoose orc (k+1) (ucbSt orc ws k) at he
    change (ucbSt orc ws k).cnt e < (ucbSt orc ws (k+1)).cnt e
    simp [ucbSt, ucbUpdate, hm, he]

theorem kuMin {L : ℕ} {P : Measure (Fin L → ℝ)} [IsProbabilityMeasure P]
    {Θ : Finset (Finset (Fin L))} {A : Finset (Fin L)}
    (hs : IsSemiBandit Θ P) (ha : IsUniqueOpt Θ P A) :
    (∀ e ∈ univ \ A, 0 < minGap Θ P A e) ∧
    ∀ B ∈ Θ, 0 < gap P A B → ∀ e ∈ B \ A, minGap Θ P A e ≤ gap P A B := by
  constructor
  · intro e he
    obtain ⟨B, hB, heB⟩ := hs.2.2.2 e
    have hne : B ≠ A := fun h => (mem_sdiff.mp he).2 (h ▸ heB)
    have hg : 0 < gap P A B := sub_pos.mpr (ha.2 B hB hne)
    unfold minGap
    split
    · next h =>
      obtain ⟨C, hC, hEq⟩ := mem_image.mp (Finset.min'_mem _ h)
      rw [← hEq]
      exact (mem_filter.mp hC).2.2
    · next h =>
      exact (h ⟨gap P A B, mem_image.mpr ⟨B, mem_filter.mpr ⟨hB, heB, hg⟩, rfl⟩⟩).elim
  · intro B hB hg e he
    unfold minGap
    split
    · exact Finset.min'_le _ _ (mem_image.mpr ⟨B, mem_filter.mpr ⟨hB, (mem_sdiff.mp he).1, hg⟩, rfl⟩)
    · exact hg.le

theorem kuRhat {L : ℕ} {P : Measure (Fin L → ℝ)} [IsProbabilityMeasure P]
    {Θ : Finset (Finset (Fin L))} {orc : (Fin L → ℝ) → Finset (Fin L)} (A : Finset (Fin L))
    (ho : IsOracle Θ orc) (ws : ℕ → Fin L → ℝ) (n : ℕ) (b : Fin L → ℝ) (τ : ℝ)
    (ht : 0 ≤ τ) (hB : ∀ B ∈ Θ, τ < gap P A B → ∀ e ∈ B \ A, b e ≤ gap P A B) :
    Rhat P orc A ws n ≤ (n:ℝ) * τ +
      ∑ e ∈ univ \ A, ∑ t ∈ kuTimes orc ws n e, kuCharge (maxCard Θ) n (b e) (ucbCnt orc ws t e) := by
  have hτ : (n:ℝ) * τ = ∑ _t ∈ Icc 1 n, τ := by simp [Nat.card_Icc]
  simp only [Rhat, kuTimes, sum_filter]
  rw [hτ, sum_comm (s:=univ \ A), ← sum_add_distrib]
  apply sum_le_sum
  intro t _
  rw [← sum_filter]
  have hnon (s : Finset (Fin L)) :
      0 ≤ ∑ e ∈ s, kuCharge (maxCard Θ) n (b e) (ucbCnt orc ws t e) :=
    sum_nonneg fun _ _ => mul_nonneg (by norm_num) (le_max_right _ _)
  split
  case isFalse => exact add_nonneg ht (hnon _)
  case isTrue h =>
    obtain ⟨hm, hf, hg⟩ := h
    let B := ucbAct orc ws t
    let Δ := gap P A B
    let K := maxCard Θ
    let c (e : Fin L) := confRad (n:ℝ) (ucbCnt orc ws t e)
    change Δ ≤ 2 * ∑ e ∈ B \ A, c e at hf
    change 0 < Δ at hg
    rcases le_or_gt Δ τ with hlow|hhigh
    · exact le_add_of_le_of_nonneg hlow (hnon _)
    have hB' : B ∈ Θ := by
      unfold B ucbAct ucbChoose
      split <;> exact (ho.1 _).1
    have hcard : ((B \ A).card : ℝ) ≤ K := by
      exact_mod_cast (show (B \ A).card ≤ K from
        (card_le_card sdiff_subset).trans (le_sup (f := Finset.card) hB'))
    have hcharge : (∑ e ∈ B \ A, b e / (2*(K:ℝ))) ≤ Δ/2 := by
      calc
        _ ≤ ∑ _e ∈ B \ A, Δ / (2*(K:ℝ)) := sum_le_sum fun e he =>
          div_le_div_of_nonneg_right (hB B hB' hhigh e he) (by positivity)
        _ = ((B \ A).card : ℝ) * (Δ / (2*(K:ℝ))) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ (K:ℝ) * (Δ / (2*(K:ℝ))) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
        _ ≤ Δ/2 := by
          by_cases hK : K = 0
          · rw [hK, Nat.cast_zero, zero_mul]
            positivity
          · exact le_of_eq (by field_simp)
    have hsub : B \ A ⊆ (univ \ A).filter (fun e => ucbMain orc ws t ∧ e ∈ B) := by
      intro e he
      obtain ⟨hb, ha⟩ := mem_sdiff.mp he
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, ha⟩, hm, hb⟩
    apply le_add_of_nonneg_of_le ht
    calc
      Δ ≤ 2 * (2 * (∑ e ∈ B \ A, c e) - ∑ e ∈ B \ A, b e / (2*(K:ℝ))) := by
        linarith only [hf, hcharge]
      _ ≤ ∑ e ∈ B \ A, kuCharge K n (b e) (ucbCnt orc ws t e) := by
        rw [mul_sum, ← sum_sub_distrib, mul_sum]
        exact sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub
        (fun _ _ _ => mul_nonneg (by norm_num) (le_max_right _ _))

theorem kuTrade {L : ℕ} {P : Measure (Fin L → ℝ)} [IsProbabilityMeasure P]
    {Θ : Finset (Finset (Fin L))} {orc : (Fin L → ℝ) → Finset (Fin L)}
    {A : Finset (Fin L)} (hs : IsSemiBandit Θ P)
    (ha : IsUniqueOpt Θ P A) (ho : IsOracle Θ orc) (n : ℕ) (b : Fin L → ℝ) (τ : ℝ)
    (ht : 0 ≤ τ) (hb : ∀ e ∈ univ \ A, 0 < b e)
    (hB : ∀ B ∈ Θ, τ < gap P A B → ∀ e ∈ B \ A, b e ≤ gap P A B) :
    ucbRegret P orc A n ≤
      ((n:ℝ) * τ + ∑ e ∈ univ \ A, (maxCard Θ:ℝ) * (24 / b e) * Real.log n) +
      (Real.pi^2/3+1) * (maxCard Θ:ℝ) * (L:ℝ) := by
  have : IsProbabilityMeasure (ktMu P n) := by unfold ktMu; infer_instance
  obtain ⟨hi,hr⟩ := ktBound (n:=n) hs ha ho
  refine hr.trans (add_le_add_left ?_ _)
  let C := (n:ℝ) * τ + ∑ e ∈ univ \ A, (maxCard Θ:ℝ) * (24 / b e) * Real.log n
  have hpt (v : Fin n → Fin L → ℝ) : Rhat P orc A (extW v) n ≤ C := by
    refine (kuRhat A ho (extW v) n b τ ht hB).trans (add_le_add_right ?_ _)
    apply sum_le_sum
    intro e he
    obtain ⟨B,hB',he'⟩ := hs.2.2.2 e
    have hK : 0 < maxCard Θ :=
      lt_of_lt_of_le (card_pos.mpr ⟨e,he'⟩) (le_sup (f:=Finset.card) hB')
    obtain ⟨hp,hj⟩ := kuInj orc (extW v) n e
    have hu := kuSum (maxCard Θ) n hK (b e) (hb e he)
      ((kuTimes orc (extW v) n e).image (fun t => ucbCnt orc (extW v) t e))
      (by
        intro i hi'
        obtain ⟨t,ht',rfl⟩ := mem_image.mp hi'
        exact hp t ht')
    rwa [sum_image hj] at hu
  exact (integral_mono hi (integrable_const C) hpt).trans_eq (by simp [C])

theorem kuFlat {L : ℕ} {P : Measure (Fin L → ℝ)} [IsProbabilityMeasure P]
    {Θ : Finset (Finset (Fin L))} {orc : (Fin L → ℝ) → Finset (Fin L)}
    {A : Finset (Fin L)} (hs : IsSemiBandit Θ P)
    (ha : IsUniqueOpt Θ P A) (ho : IsOracle Θ orc) (n : ℕ) (b τ : ℝ)
    (ht : 0 ≤ τ) (hb : 0 < b)
    (hB : ∀ B ∈ Θ, τ < gap P A B → b ≤ gap P A B) :
    ucbRegret P orc A n ≤ (n:ℝ) * τ + (maxCard Θ:ℝ) * L * (24 / b) * Real.log n +
      (Real.pi^2/3+1) * (maxCard Θ:ℝ) * (L:ℝ) := by
  have hl : ((univ \ A).card:ℝ) ≤ (L:ℝ) := by
    exact_mod_cast (card_le_univ (univ \ A)).trans_eq (Fintype.card_fin L)
  have hn := Real.log_natCast_nonneg n
  refine (kuTrade hs ha ho n (fun _ => b) τ ht (fun _ _ => hb)
    (fun B h h' _ _ => hB B h h')).trans (add_le_add_left (add_le_add_right ?_ _) _)
  rw [sum_const, nsmul_eq_mul]
  calc
    _ ≤ (L:ℝ) * ((maxCard Θ:ℝ) * (24 / b) * Real.log n) :=
      mul_le_mul_of_nonneg_right hl (by positivity)
    _ = _ := by ring

theorem kuPower (K : ℕ) : (K:ℝ) ≤ (K:ℝ) ^ ((4:ℝ)/3) := by
  by_cases hk : K = 0
  · rw [hk, Nat.cast_zero]
    positivity
  exact Real.self_le_rpow_of_one_le (by exact_mod_cast (show 1 ≤ K by omega)) (by norm_num)

theorem prove_claim_1 : claim_1 := by
  intro L Θ P _ A orc Δ hs ha ho hd hu n
  have h := kuFlat hs ha ho n Δ 0 le_rfl hd (by
    intro B hB hp
    have hne : B ≠ A := by
      rintro rfl
      simp [gap] at hp
    exact (hu B hB hne).ge)
  rw [mul_zero,zero_add] at h
  have hn := Real.log_natCast_nonneg n
  have hK := kuPower (maxCard Θ)
  refine h.trans (add_le_add_left ?_ _)
  gcongr
  norm_num

theorem prove_claim_6 : claim_6 := by
  intro L Θ P _ A orc Δ hs ha ho hd hu n
  have h := kuFlat hs ha ho n Δ 0 le_rfl hd (by
    intro B hB hp
    have hne : B ≠ A := by
      rintro rfl
      simp [gap] at hp
    exact (hu B hB hne).ge)
  rw [mul_zero,zero_add] at h
  have hn := Real.log_natCast_nonneg n
  refine h.trans (add_le_add_left ?_ _)
  gcongr
  norm_num

theorem prove_claim_4 : claim_4 := by
  intro L Θ P _ A orc hs ha ho n
  obtain ⟨hb,hB⟩ := kuMin hs ha
  have h := kuTrade hs ha ho n (minGap Θ P A) 0 le_rfl hb hB
  rw [mul_zero, zero_add] at h
  refine h.trans (add_le_add_left (sum_le_sum ?_) _)
  intro e he
  have hp := hb e he
  have hn := Real.log_natCast_nonneg n
  have hK := kuPower (maxCard Θ)
  gcongr
  norm_num

theorem prove_claim_7 : claim_7 := by
  intro L Θ P _ A orc hs ha ho n
  obtain ⟨hb,hB⟩ := kuMin hs ha
  have h := kuTrade hs ha ho n (minGap Θ P A) 0 le_rfl hb hB
  rw [mul_zero, zero_add] at h
  refine h.trans (add_le_add_left (sum_le_sum ?_) _)
  intro e he
  have hp := hb e he
  have hn := Real.log_natCast_nonneg n
  gcongr
  norm_num

theorem prove_claim_8 : claim_8 := by
  intro L Θ P _ A orc hs ha ho n
  let X := (maxCard Θ:ℝ) * (L:ℝ) * (n:ℝ) * Real.log n
  have hlog := Real.log_natCast_nonneg n
  have hx : 0 ≤ X := by unfold X; positivity
  by_cases he : X = 0
  · have h := prove_claim_7 L Θ P A orc hs ha ho n
    have h0 : (maxCard Θ:ℝ) = 0 ∨ Real.log (n:ℝ) = 0 := by
      by_cases hl : L = 0
      · left
        have hb : maxCard Θ ≤ L := by
          apply Finset.sup_le
          intro B _
          exact (card_le_univ B).trans_eq (Fintype.card_fin _)
        exact_mod_cast (show maxCard Θ = 0 by omega)
      by_cases hn : n = 0
      · right; simp [hn]
      unfold X at he
      simp only [mul_eq_zero, Nat.cast_eq_zero, hn, hl, or_false] at he
      exact_mod_cast he
    rcases h0 with hz|hz <;> simpa [hz] using h
  have hxp := lt_of_le_of_ne hx (Ne.symm he)
  have hn : 0 < (n:ℝ) := by
    by_contra! hn
    have h0 : (n:ℝ) = 0 := le_antisymm hn (by positivity)
    exact he (by simp [X,h0])
  let z := Real.sqrt X
  have hz : 0 < z := Real.sqrt_pos_of_pos hxp
  have ht : 0 < z/(n:ℝ) := by positivity
  have h := kuFlat hs ha ho n (z/n) (z/n) ht.le ht (fun _ _ ht' => ht'.le)
  refine h.trans (add_le_add_left ?_ _)
  have he' : (maxCard Θ:ℝ) * L * (24 / (z/n)) * Real.log n = 24 * z := by
    have hs' : z^2 = X := Real.sq_sqrt hx
    field_simp
    unfold X at hs'
    nlinarith only [hs']
  rw [he',mul_div_cancel₀ _ hn.ne']
  change z + 24 * z ≤ 47 * z
  linarith

end Sub.S11078
