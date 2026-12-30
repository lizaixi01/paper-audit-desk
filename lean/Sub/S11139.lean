import Audit.A10732
import Audit.A10732s1
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.FinCases
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Function.Floor

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11139

open MeasureTheory Finset ProbabilityTheory Filter Audit.A10732 Audit.A10732s1

open scoped ENNReal Classical Topology

theorem threshold_iff {k : ℕ} (p r : Fin k → ℝ) (t : Fin k)
    (a x : ℝ) (ha : 0 < a) (hp : ∀ j, 0 ≤ p j) :
    leQuantCS p r t a x ↔
      (∑ j ∈ Finset.univ.erase t, if r j < x then p j else 0) < a := by
  constructor
  · intro h
    let A := (Finset.univ.erase t).filter fun j => r j < x
    by_cases e : A.Nonempty
    · obtain ⟨i, hi, hm⟩ := Finset.exists_max_image A r e
      have hx := (Finset.mem_filter.mp hi).2
      by_contra! bad
      apply not_le_of_gt hx (h (r i) (bad.trans ?_))
      apply sum_le_sum
      intro j hj
      split
      next hjx =>
        rw [ite_eq_left (hm j (Finset.mem_filter.mpr ⟨hj,hjx⟩))]
      next =>
        split
        · exact hp _
        · exact le_rfl
    · have eq : (∑ j ∈ Finset.univ.erase t, if r j < x then p j else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        exact ite_eq_right fun h' => e ⟨j,Finset.mem_filter.mpr ⟨hj,h'⟩⟩
      rwa [eq]
  · intro h q hq
    by_contra! bad
    apply h.not_ge (hq.trans ?_)
    apply sum_le_sum
    intro j hj
    split
    next hjq => rw [ite_eq_left (lt_of_le_of_lt hjq bad)]
    next =>
      split
      · exact hp _
      · exact le_rfl

theorem same_band {n d : ℕ} (w : (Fin d → ℝ) → ℝ)
    (S : Score d) (α : ℝ) (z : Sample n d) (hw : ∀ x, 0 ≤ w x) (ha : α < 1)
    (hW : 0 < ∑ i, w (z i).1) :
    ((z (Fin.last n)).2 ∈ bandCS S (rawCS w) (Fin.last n) (1-α) z (z (Fin.last n)).1)
      ↔ z ∈ bandEvent n w S α := by
  let t := Fin.last n
  have pos (j : Fin (n+1)) : 0 ≤ normCS (rawCS w z) j := div_nonneg (hw _) hW.le
  change leQuantCS (normCS (rawCS w (Function.update z t (z t))))
    (scoresCS S (Function.update z t (z t))) t (1-α)
    (scoresCS S (Function.update z t (z t)) t) ↔ _
  rw [Function.update_eq_self,threshold_iff _ _ _ _ _ (sub_pos.mpr ha) pos,
    Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_castSucc, add_sub_cancel_right]
  simp only [bandEvent, Set.mem_ofPred_eq, hW,true_and]
  rfl


variable {Y : Type} {m k : ℕ}

abbrev Seq (k : ℕ) (Y : Type) := Fin k → Y
abbrev Rule (Y : Type) := Y → Multiset Y → ℝ

noncomputable def bad (t : Fin k) (w : Y → ℝ) (B : Set (Seq k Y)) (z : Seq k Y) : ℝ :=
  if z ∈ B then 0 else w (z t)

def pass (t : Fin k) (w : Y → ℝ) (S : Rule Y) (α : ℝ) : Set (Seq k Y) :=
  {z | let r := fun i => S (z i) (((univ.erase i).val).map z)
       (∑ i, if r i < r t then w (z i) / ∑ j, w (z j) else 0) < 1 - α}

noncomputable def repeatLaw [MeasurableSpace Y] (k : ℕ) (P : Measure Y) :
    Measure (Seq k Y) := Measure.pi (fun _ => P)

instance repProb [MeasurableSpace Y] (k : ℕ) (P : Measure Y) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (repeatLaw k P) := by
  unfold repeatLaw
  infer_instance

noncomputable def tilt [MeasurableSpace Y] (P : Measure Y) (w : Y → ℝ) :=
  P.withDensity (fun y => ENNReal.ofReal (w y))

noncomputable def testLaw [MeasurableSpace Y] (t : Fin k) (P Q : Measure Y) :
    Measure (Seq k Y) := Measure.pi (fun i => if i = t then Q else P)

instance testProb [MeasurableSpace Y] (t : Fin k) (P Q : Measure Y)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] : IsProbabilityMeasure (testLaw t P Q) := by
  have (i : Fin k) : IsProbabilityMeasure (if i = t then Q else P) := by split <;> infer_instance
  unfold testLaw
  infer_instance

theorem tilted [MeasurableSpace Y] {P : Measure Y} [IsProbabilityMeasure P]
    {w : Y → ℝ} [IsProbabilityMeasure (tilt P w)] (hw : Measurable w) (t : Fin k) :
    testLaw t P (tilt P w) = tilt (repeatLaw k P) (fun z => w (z t)) := by
  have (i : Fin k) : IsProbabilityMeasure (if i = t then tilt P w else P) := by
    split <;> infer_instance
  unfold testLaw
  apply Measure.pi_eq
  intro U hu
  rw [tilt,withDensity_apply _ (MeasurableSet.univ_pi hu),repeatLaw,Measure.restrict_pi_pi]
  have m : Measurable (fun y => ENNReal.ofReal (w y)) := hw.ennreal_ofReal
  rw [← lintegral_map m (measurable_pi_apply t)]
  change (∫⁻ x, ENNReal.ofReal (w x) ∂(Measure.pi fun i => P.restrict (U i)).map
    (Function.eval t)) = _
  rw [Measure.pi_map_eval,lintegral_smul_measure,smul_eq_mul]
  conv_rhs => rw [← Finset.prod_erase_mul _ _ (mem_univ t)]
  congr 1
  · refine prod_congr rfl (fun i hi => ?_)
    rw [Measure.restrict_apply_univ,ite_eq_right (mem_erase.mp hi).1]
  · rw [ite_eq_left rfl,tilt,withDensity_apply _ (hu t)]

theorem weightFacts [MeasurableSpace Y] {P : Measure Y} [IsProbabilityMeasure P] {w : Y → ℝ}
    [IsProbabilityMeasure (tilt P w)] (hw : Measurable w) (hp : ∀ y, 0 ≤ w y) :
    Integrable w P ∧ (∫ y, w y ∂P) = 1 := by
  have m : Measurable (fun y => ENNReal.ofReal (w y)) := hw.ennreal_ofReal
  have f : ∀ᵐ y ∂P, ENNReal.ofReal (w y) < ∞ := ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)
  have i : Integrable (fun _ => (1 : ℝ)) (tilt P w) := integrable_const _
  have r := (integrable_withDensity_iff_integrable_smul' m f).mp i
  have l : (∫ _y, (1 : ℝ) ∂tilt P w) = 1 := by simp
  rw [tilt,integral_withDensity_eq_integral_toReal_smul m f] at l
  simp only [ENNReal.toReal_ofReal (hp _),smul_eq_mul,mul_one] at r l
  exact ⟨r,l⟩

theorem badFacts [MeasurableSpace Y] {P : Measure Y} [IsProbabilityMeasure P] {w : Y → ℝ}
    [IsProbabilityMeasure (tilt P w)] (hw : Measurable w) (hp : ∀ y, 0 ≤ w y)
    (t : Fin k) {B : Set (Seq k Y)} (hb : NullMeasurableSet B (testLaw t P (tilt P w))) :
    Integrable (bad t w B) (repeatLaw k P) ∧
    (∫ z, bad t w B z ∂repeatLaw k P) = 1 - (testLaw t P (tilt P w)).real B := by
  let ν := testLaw t P (tilt P w)
  let g := fun z => (1 : ℝ) - B.indicator (fun _ => (1 : ℝ)) z
  have i : Integrable g ν := (integrable_const _).sub ((integrable_const _).indicator₀ hb)
  have l : (∫ z, g z ∂ν) = 1 - ν.real B := by
    unfold g
    rw [integral_sub (integrable_const _) ((integrable_const _).indicator₀ hb),integral_indicator₀ hb]
    simp [ν]
  have m : Measurable (fun z : Seq k Y => ENNReal.ofReal (w (z t))) :=
    (hw.comp (measurable_pi_apply t)).ennreal_ofReal
  have f : ∀ᵐ z ∂repeatLaw k P, ENNReal.ofReal (w (z t)) < ∞ :=
    ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)
  have eq : bad t w B = fun z => (ENNReal.ofReal (w (z t))).toReal • g z := by
    funext z
    by_cases hz : z ∈ B <;> simp [bad,g,hz,ENNReal.toReal_ofReal (hp _)]
  have name : ν = (repeatLaw k P).withDensity (fun z => ENNReal.ofReal (w (z t))) := tilted hw t
  rw [eq]
  constructor
  · apply (integrable_withDensity_iff_integrable_smul' m f).mp
    rwa [← name]
  · rw [← integral_withDensity_eq_integral_toReal_smul m f,← name]
    exact l

theorem evalMP [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P] (i : Fin m) :
    MeasurePreserving (fun z : Seq m Y => z i) (repeatLaw m P) P :=
  measurePreserving_eval (fun _ => P) i

theorem subsample [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P]
    (e : Fin k ↪ Fin m) :
    MeasurePreserving (fun z : Seq m Y => z ∘ e) (repeatLaw m P) (repeatLaw k P) := by
  let v (i : Fin m) := fun z : Seq m Y => z i
  have mi (i : Fin m) : Measurable (v i) := measurable_pi_apply i
  refine ⟨Measurable.of_eval (fun i => mi (e i)),?_⟩
  have h : iIndepFun v (repeatLaw m P) :=
    iIndepFun_pi (μ := fun _ : Fin m => P) (X := fun _ => id) (fun _ => aemeasurable_id)
  have r := (iIndepFun_iff_map_fun_eq_pi_map (f := fun i => v (e i))
    (fun i => (mi (e i)).aemeasurable)).mp (h.precomp e.injective)
  have H (i : Fin k) : (repeatLaw m P).map (v (e i)) = P := (evalMP P (e i)).map_eq
  simp_rw [H] at r
  exact r

theorem subsampleIntegral [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P]
    (e : Fin k ↪ Fin m) {f : Seq k Y → ℝ} (i : Integrable f (repeatLaw k P)) :
    (∫ z, f (z ∘ e) ∂repeatLaw m P) = ∫ z, f z ∂repeatLaw k P := by
  have r := subsample P e
  have h : AEStronglyMeasurable f ((repeatLaw m P).map (fun z => z ∘ e)) := by
    rw [r.map_eq]; exact i.aestronglyMeasurable
  exact (integral_map r.measurable.aemeasurable h).symm.trans (by rw [r.map_eq])

theorem ratioLimit (k : ℕ) :
    Tendsto (fun m : ℕ => (m.descFactorial k : ℝ) / (m : ℝ)^k) atTop (𝓝 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : Tendsto (fun m : ℕ => 1 - (k : ℝ) / m) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ)) (f := atTop)).sub
        ((tendsto_const_nhds (x := (k : ℝ))).div_atTop
          (tendsto_natCast_atTop_atTop (R := ℝ))))
    have r := h.mul ih
    rw [one_mul] at r
    apply r.congr'
    filter_upwards [eventually_ge_atTop k,eventually_gt_atTop (0 : ℕ)] with m hm h0
    rw [Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub hm,pow_succ]
    have t : (m : ℝ) ≠ 0 := by positivity
    field_simp

def Empirical : Prop :=
  ∀ (k m : ℕ) (t : Fin k), 0 < m →
  ∀ (v : Fin m → ℝ), (∀ j, 0 ≤ v j) →
  ∀ (T : Rule (Fin m)) (α : ℝ), 0 < α → α < 1 →
  (∑ i : Seq k (Fin m), bad t v (pass t v T α) i) ≤
    α * ∑ i : Seq k (Fin m), v (i t)

def pull {U : Type} (g : U → Y) (S : Rule Y) : Rule U :=
  fun x u => S (g x) (u.map g)

theorem passPull {U : Type} (g : U → Y) (S : Rule Y) (w : Y → ℝ) (α : ℝ)
    (t : Fin k) (i : Seq k U) :
    i ∈ pass t (w ∘ g) (pull g S) α ↔ g ∘ i ∈ pass t w S α := by
  simp only [pass,pull,Set.mem_ofPred_eq,Multiset.map_map,Function.comp_apply]

theorem injectionSum (F : Seq k (Fin m) → ℝ) (h : ∀ x, 0 ≤ F x) :
    (∑ e : Fin k ↪ Fin m, F e) ≤ ∑ i, F i := by
  let g : (Fin k ↪ Fin m) ↪ Seq k (Fin m) := ⟨fun x => x,Function.Embedding.coe_injective⟩
  have e := sum_le_sum_of_subset_of_nonneg
    (subset_univ (univ.map g)) (f := F) (fun x _ _ => h x)
  rw [sum_map] at e
  exact e

theorem extendSample (a : Empirical) [MeasurableSpace Y] {P : Measure Y}
    [IsProbabilityMeasure P] {w : Y → ℝ} [IsProbabilityMeasure (tilt P w)]
    (hw : Measurable w) (hp : ∀ y, 0 ≤ w y)
    (t : Fin k) (S : Rule Y) (α : ℝ) (l : 0 < α) (u : α < 1)
    {B : Set (Seq k Y)} (hb : NullMeasurableSet B (testLaw t P (tilt P w)))
    (e : ∀ z, bad t w B z = bad t w (pass t w S α) z) :
    1 - α ≤ (testLaw t P (tilt P w)).real B := by
  obtain ⟨i,h⟩ := badFacts hw hp t hb
  obtain ⟨wi,wh⟩ := weightFacts (P := P) hw hp
  let d := 1 - (testLaw t P (tilt P w)).real B
  have bd (m : ℕ) (hm : 0 < m) :
      (m.descFactorial k : ℝ) * d ≤ α * (m : ℝ)^k := by
    let f (j : Fin k ↪ Fin m) (z : Seq m Y) := bad t w B (z ∘ j)
    let g (j : Seq k (Fin m)) (z : Seq m Y) := w (z (j t))
    let μ := repeatLaw m P
    have fi (j : Fin k ↪ Fin m) : Integrable (f j) μ :=
      (subsample P j).integrable_comp_of_integrable i
    have fh (j : Fin k ↪ Fin m) : (∫ z, f j z ∂μ) = d :=
      (subsampleIntegral P j i).trans h
    have gi (j : Seq k (Fin m)) : Integrable (g j) μ :=
      (evalMP P (j t)).integrable_comp_of_integrable wi
    have gh (j : Seq k (Fin m)) : (∫ z, g j z ∂μ) = 1 := by
      have r := evalMP P (j t)
      have h' : AEStronglyMeasurable w (μ.map (fun z => z (j t))) := by
        unfold μ
        rw [r.map_eq]
        exact wi.aestronglyMeasurable
      exact (integral_map r.measurable.aemeasurable h').symm.trans (by rw [r.map_eq]; exact wh)
    have le (z : Seq m Y) : (∑ j, f j z) ≤ α * ∑ j, g j z := by
      let F (j : Seq k (Fin m)) := bad t (w ∘ z) (pass t (w ∘ z) (pull z S) α) j
      have fn (j : Seq k (Fin m)) : 0 ≤ F j := by
        unfold F bad
        split
        · exact le_rfl
        · exact hp _
      have fe (j : Fin k ↪ Fin m) : f j z = F j := by
        unfold f F
        rw [e]
        simp only [bad,passPull,Function.comp_apply]
      simp_rw [fe]
      exact (injectionSum F fn).trans
        (a k m t hm (w ∘ z) (fun _ => hp _) (pull z S) α l u)
    have r := integral_mono (integrable_finsetSum (f := f) univ (fun j _ => fi j))
      ((integrable_finsetSum (f := g) univ (fun j _ => gi j)).const_mul α) le
    rw [integral_const_mul,integral_finsetSum _ (fun j _ => fi j),
      integral_finsetSum _ (fun j _ => gi j)] at r
    simp only [fh,gh,sum_const,card_univ,nsmul_eq_mul,mul_one,Fintype.card_embedding_eq,
      Fintype.card_fin,Seq,Fintype.card_fun,Nat.cast_pow] at r
    exact r
  have lim := (ratioLimit k).mul_const d
  rw [one_mul] at lim
  have z : d ≤ α := by
    apply le_of_tendsto lim
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ (by positivity : 0 < (m : ℝ)^k)).mpr (bd m hm)
  unfold d at z
  linarith

theorem rawPass {X : Type} (w : X → ℝ) (hp : ∀ x, 0 ≤ w x) (t : Fin k)
    (S : ScoreCS X) (α : ℝ) (hα : α < 1) (z : SampleCS X k) :
    (z t).2 ∈ bandCS S (rawCS w) t (1-α) z (z t).1 ↔
      z ∈ pass t (fun u => w u.1) S α := by
  change leQuantCS (normCS (rawCS w (Function.update z t (z t))))
    (scoresCS S (Function.update z t (z t))) t (1-α)
    (scoresCS S (Function.update z t (z t)) t) ↔ _
  have h (j : Fin k) : 0 ≤ normCS (rawCS w z) j :=
    div_nonneg (hp _) (sum_nonneg (fun i _ => hp _))
  rw [Function.update_eq_self,threshold_iff _ _ _ _ _ (sub_pos.mpr hα) h,
    sum_erase_eq_sub (mem_univ t),ite_eq_right (lt_irrefl _),sub_zero]
  rfl

theorem badBand {n d : ℕ} (w : (Fin d → ℝ) → ℝ) (S : Score d)
    (α : ℝ) (z : Sample n d) (hw : ∀ x, 0 ≤ w x) (ha : α < 1) :
    bad (Fin.last n) (fun u => w u.1) (bandEvent n w S α) z =
      bad (Fin.last n) (fun u => w u.1) (pass (Fin.last n) (fun u => w u.1) S α) z := by
  unfold bad
  by_cases e : w (z (Fin.last n)).1 = 0
  · simp [e]
  have hW : 0 < ∑ i, w (z i).1 :=
    lt_of_lt_of_le (lt_of_le_of_ne (hw _) (Ne.symm e))
      (single_le_sum (f := fun i => w (z i).1) (fun i _ => hw _) (mem_univ (Fin.last n)))
  rw [← same_band w S α z hw ha hW, rawPass w hw _ S α ha z]

theorem empiricalSecond (a : Empirical) : Audit.A10732s1.claim_1 := by
  intro n d P i w hw hp j S α l u
  dsimp only
  intro hb
  let v := fun x : Obs d => w x.1
  have : IsProbabilityMeasure (tilt P v) := j
  exact extendSample a (P := P) (w := v) (hw.comp measurable_fst)
    (fun x => hp _) (Fin.last n) S α l u hb (fun z => badBand w S α z hp u)

theorem passMeas {X : Type} [MeasurableSpace X] (t : Fin k)
    (w : X → ℝ) (hw : Measurable w) (S : ScoreCS X)
    (hm : Measurable (scoresCS S (n := k))) (α : ℝ) :
    MeasurableSet (pass t (fun z => w z.1) S α) := by
  have m (i : Fin k) : Measurable (fun z : SampleCS X k => w (z i).1) :=
    hw.comp (measurable_fst.comp (measurable_pi_apply i))
  have r (i : Fin k) : Measurable (fun z : SampleCS X k => scoresCS S z i) :=
    (measurable_pi_apply i).comp hm
  have s := Finset.measurable_fun_sum (f := fun i (z : SampleCS X k) => w (z i).1)
    univ (fun i _ => m i)
  have v := Finset.measurable_fun_sum
    (f := fun i (z : SampleCS X k) =>
      if scoresCS S z i < scoresCS S z t then w (z i).1 / ∑ j, w (z j).1 else 0)
    univ (fun i _ => Measurable.ite (measurableSet_lt (r i) (r t)) ((m i).div s) measurable_const)
  exact measurableSet_lt v (show Measurable (fun _ : SampleCS X k => 1-α) from measurable_const)

theorem empiricalFirst (a : Empirical) : Audit.A10732.claim_1 := by
  intro X m n t P Q p q K v ac S hm α l u
  dsimp only
  let w := fun x => (Q.rnDeriv P x).toReal
  have hw : Measurable w := (Q.measurable_rnDeriv P).ennreal_toReal
  have hp (x) : 0 ≤ w x := ENNReal.toReal_nonneg
  let F := fun z : X × ℝ => w z.1
  have e : Q ⊗ₘ K = tilt (P ⊗ₘ K) F := by
    have d : P.withDensity (fun x => ENNReal.ofReal (w x)) = Q := by
      apply Eq.trans _ (Q.withDensity_rnDeriv_eq P ac)
      apply withDensity_congr_ae
      filter_upwards [Q.rnDeriv_lt_top P] with x h
      exact ENNReal.ofReal_toReal h.ne
    exact (congrArg (fun R => R ⊗ₘ K) d.symm).trans
      (Measure.withDensity_compProd hw.ennreal_ofReal)
  have : IsProbabilityMeasure (tilt (P ⊗ₘ K) F) := by rw [← e]; infer_instance
  have B : {z : SampleCS X n | (z t).2 ∈ bandCS S (rawCS w) t (1-α) z (z t).1} =
      pass t F S α := Set.ext fun z => rawPass w hp t S α u z
  change 1-α ≤ (testLaw t (P ⊗ₘ K) (Q ⊗ₘ K)).real
    {z : SampleCS X n | (z t).2 ∈ bandCS S (rawCS w) t (1-α) z (z t).1}
  rw [B,e]
  exact extendSample a (P := P ⊗ₘ K) (w := F) (hw.comp measurable_fst)
    (fun _ => hp _) t S α l u (passMeas t w hw S hm α).nullMeasurableSet (fun z => rfl)

noncomputable def flat (m : ℕ) : Measure (Fin m) := (m : ℝ≥0∞)⁻¹ • Measure.count

instance flatProb (m : ℕ) [NeZero m] : IsProbabilityMeasure (flat m) := by
  constructor
  have e : (m : ℝ≥0∞) ≠ 0 := by exact_mod_cast NeZero.ne m
  simp [flat,Measure.count_univ,ENNReal.inv_mul_cancel e]

theorem flatPoint (j : Fin m) : (flat m) {j} = (m : ℝ≥0∞)⁻¹ := by simp [flat]

theorem flatRep (m k : ℕ) [NeZero m] (j : Seq k (Fin m)) :
    (repeatLaw k (flat m)).real {j} = ((m : ℝ)⁻¹)^k := by
  rw [Measure.real_def,repeatLaw,Measure.pi_singleton]
  simp [flatPoint]

theorem flatMap [MeasurableSpace Y] (z : Fin m → Y) [NeZero m] (k : ℕ) :
    MeasurePreserving (fun i : Seq k (Fin m) => z ∘ i)
      (repeatLaw k (flat m)) (repeatLaw k ((flat m).map z)) := by
  have mz : Measurable z := Measurable.of_discrete
  refine ⟨Measurable.of_eval (fun i => mz.comp (measurable_pi_apply i)),?_⟩
  exact Measure.pi_map_pi (μ := fun _ : Fin k => flat m) (f := fun _ : Fin k => z)
    (fun _ => mz.aemeasurable)

theorem flatEval [MeasurableSpace Y] (z : Fin m → Y) [NeZero m] {f : Seq k Y → ℝ}
    (hf : Integrable f (repeatLaw k ((flat m).map z))) :
    (∫ x, f x ∂repeatLaw k ((flat m).map z)) =
      ((m : ℝ)⁻¹)^k * ∑ i : Seq k (Fin m), f (z ∘ i) := by
  have mp := flatMap z k
  have h : AEStronglyMeasurable f
      ((repeatLaw k (flat m)).map (fun i => z ∘ i)) := by
    rw [mp.map_eq]
    exact hf.aestronglyMeasurable
  rw [← mp.map_eq,integral_map mp.measurable.aemeasurable h]
  have iv : Integrable (fun i : Seq k (Fin m) => f (z ∘ i)) (repeatLaw k (flat m)) :=
    mp.integrable_comp_of_integrable hf
  rw [integral_fintype iv,mul_sum]
  simp only [flatRep,smul_eq_mul]

theorem normalized [MeasurableSpace Y] (z : Fin m → Y) [NeZero m] {w : Y → ℝ}
    (hw : Measurable w) (hp : ∀ y, 0 ≤ w y) (e : ∑ i, w (z i) = (m : ℝ)) :
    IsProbabilityMeasure (tilt ((flat m).map z) w) := by
  have mz : Measurable z := Measurable.of_discrete
  have n : (m : ℝ≥0∞) ≠ 0 := by exact_mod_cast NeZero.ne m
  constructor
  rw [tilt,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    lintegral_map hw.ennreal_ofReal mz,lintegral_fintype]
  simp_rw [flatPoint]
  rw [← sum_mul,← ENNReal.ofReal_sum_of_nonneg (fun i _ => hp _),e]
  simp [ENNReal.mul_inv_cancel n]

theorem fromPush [MeasurableSpace Y] (z : Fin m → Y) [NeZero m] (t : Fin k)
    {w : Y → ℝ} [IsProbabilityMeasure (tilt ((flat m).map z) w)]
    (hw : Measurable w) (hp : ∀ y, 0 ≤ w y)
    {B : Set (Seq k Y)} (hb : NullMeasurableSet B
      (testLaw t ((flat m).map z) (tilt ((flat m).map z) w)))
    (α : ℝ)
    (r : 1 - α ≤ (testLaw t ((flat m).map z) (tilt ((flat m).map z) w)).real B) :
    (∑ i : Seq k (Fin m), bad t w B (z ∘ i)) ≤
      α * ∑ i : Seq k (Fin m), w (z (i t)) := by
  have mz : Measurable z := Measurable.of_discrete
  let P := (flat m).map z
  have : IsProbabilityMeasure P := by
    constructor
    simp [P,Measure.map_apply mz]
  obtain ⟨i,h⟩ := badFacts (P := P) hw hp t hb
  obtain ⟨wi,wh⟩ := weightFacts (P := P) hw hp
  have mpt := evalMP P t
  have iw : Integrable (fun x => w (x t)) (repeatLaw k P) :=
    mpt.integrable_comp_of_integrable wi
  have ew : (∫ x, w (x t) ∂repeatLaw k P) = 1 := by
    have m : AEStronglyMeasurable w ((repeatLaw k P).map (fun x => x t)) := by
      rw [mpt.map_eq]; exact wi.aestronglyMeasurable
    exact (integral_map mpt.measurable.aemeasurable m).symm.trans (by rw [mpt.map_eq]; exact wh)
  rw [flatEval z i] at h
  rw [flatEval z iw] at ew
  have mm : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  apply le_of_mul_le_mul_left _ (show 0 < ((m : ℝ)⁻¹)^k by positivity)
  rw [h,mul_left_comm]
  simp only [Function.comp_apply] at ew
  rw [ew,mul_one]
  linarith

def FiniteLaw : Prop :=
  ∀ (n m : ℕ) [NeZero m] (v : Fin m → ℝ), (∀ i, 0 ≤ v i) →
    (∑ i, v i) = (m : ℝ) →
    ∀ (S : Rule (Fin m)) (α : ℝ), 0 < α → α < 1 →
    (∑ i : Seq (n+1) (Fin m), bad (Fin.last n) v (pass (Fin.last n) v S α) i) ≤
      α * ∑ i : Seq (n+1) (Fin m), v (i (Fin.last n))

theorem finiteAtLast (h : FiniteLaw) (n m : ℕ) [NeZero m] (v : Fin m → ℝ)
    (hp : ∀ j, 0 ≤ v j) (T : Rule (Fin m)) (α : ℝ) (l : 0 < α) (r : α < 1) :
    (∑ i : Seq (n+1) (Fin m), bad (Fin.last n) v (pass (Fin.last n) v T α) i) ≤
      α * ∑ i : Seq (n+1) (Fin m), v (i (Fin.last n)) := by
  by_cases hw : 0 < ∑ j, v j
  · let c := (m : ℝ) / ∑ j, v j
    let u := fun j => c * v j
    have mp : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
    have cp : 0 < c := div_pos mp hw
    have total : ∑ j, u j = (m : ℝ) := by
      unfold u c
      rw [← mul_sum,div_mul_cancel₀ _ hw.ne']
    have H := h n m u (fun j => mul_nonneg cp.le (hp j)) total T α l r
    let t := Fin.last n
    have eq : pass t u T α = pass t v T α := by
      ext z
      have e (j : Fin m) :
          u j / (∑ i, u (z i)) = v j / (∑ i, v (z i)) := by
        simp only [u,← mul_sum,mul_div_mul_left _ _ cp.ne']
      simp only [pass,Set.mem_ofPred_eq,e]
    have e (z : Seq (n+1) (Fin m)) : bad t u (pass t u T α) z =
        c * bad t v (pass t v T α) z := by
      rw [eq]
      unfold bad
      split <;> simp [u]
    change (∑ z, bad t u (pass t u T α) z) ≤ α * ∑ z : Seq (n+1) (Fin m), u (z t) at H
    simp_rw [e] at H
    change (∑ z, c * bad t v (pass t v T α) z) ≤ α * ∑ z : Seq (n+1) (Fin m), c * v (z t) at H
    rw [← mul_sum,← mul_sum,mul_left_comm α] at H
    exact le_of_mul_le_mul_left H cp
  · have zero (j : Fin m) : v j = 0 := le_antisymm
      ((single_le_sum (f := v) (fun i _ => hp i) (mem_univ j)).trans (not_lt.mp hw)) (hp j)
    simp [bad,zero]

theorem reorderScore (e : Equiv.Perm (Fin k)) (z : Seq k Y) (i : Fin k) :
    ((univ.erase i).val.map (z ∘ e)) = ((univ.erase (e i)).val.map z) := by
  have u : (univ.erase i).map e.toEmbedding = univ.erase (e i) := by
    rw [map_erase,map_univ_equiv]; rfl
  rw [← u]
  change _ = (((univ.erase i).val.map e).map z)
  rw [Multiset.map_map]

theorem badReindex (w : Y → ℝ) (T : Rule Y) (α : ℝ) (t : Fin k)
    (e : Equiv.Perm (Fin k)) (z : Seq k Y) :
    bad t w (pass t w T α) (z ∘ e) = bad (e t) w (pass (e t) w T α) z := by
  have h : z ∘ e ∈ pass t w T α ↔ z ∈ pass (e t) w T α := by
    let r := fun i => T (z i) ((univ.erase i).val.map z)
    have s : ∑ j, w (z (e j)) = ∑ j, w (z j) := Equiv.sum_comp e (fun j => w (z j))
    have u := Equiv.sum_comp e (fun i => if r i < r (e t) then w (z i) / ∑ j, w (z j) else 0)
    simp only [pass,Set.mem_ofPred_eq,reorderScore e z] 
    simp only [Function.comp_apply,s]
    exact iff_of_eq (congrArg (fun x : ℝ => x < 1 - α) u)
  simp only [bad,h,Function.comp_apply]

theorem toEmpirical (h : FiniteLaw) : Empirical := by
  intro k m t hm v hp T α l r
  have : NeZero m := ⟨hm.ne'⟩
  cases k with
  | zero => exact Fin.elim0 t
  | succ n =>
    let b := Fin.last n
    let e := Equiv.swap b t
    let q : Equiv.Perm (Seq (n+1) (Fin m)) :=
      (e.symm.arrowCongr (Equiv.refl (Fin m)))
    have E (z : Seq (n+1) (Fin m)) : q z = z ∘ e := rfl
    have H := finiteAtLast h n m v hp T α l r
    rw [← Equiv.sum_comp q (bad b v (pass b v T α)),← Equiv.sum_comp q (fun i => v (i b))] at H
    have eb : e b = t := Equiv.swap_apply_left _ _
    simp only [E,badReindex,Function.comp_apply,eb] at H
    exact H

theorem pullLaw {U : Type} (g : U → Y) (z : Y → U) (h : Function.LeftInverse g z)
    (T : Rule Y) (v : Y → ℝ) (α : ℝ) (t : Fin k) (i : Seq k Y) :
    bad t (v ∘ g) (pass t (v ∘ g) (pull g T) α) (z ∘ i) =
    bad t v (pass t v T α) i := by
  have eq : g ∘ (z ∘ i) = i := funext fun j => h (i j)
  unfold bad
  rw [passPull,eq]
  simp only [Function.comp_apply,h _]

theorem finiteFirst (h : Audit.A10732.claim_1) : FiniteLaw := by
  intro n m nm v hp e T α l u
  let P := flat m
  let Q := tilt P v
  have mv : Measurable v := Measurable.of_discrete
  have pm : IsProbabilityMeasure Q := by
    simpa [Q,P] using normalized (id : Fin m → Fin m) mv hp e
  let K := Kernel.const (Fin m) (Measure.dirac (0 : ℝ))
  let z : Fin m → Fin m × ℝ := fun i => (i,0)
  let S : ScoreCS (Fin m) := pull Prod.fst T
  let t := Fin.last n
  have hm : Measurable (scoresCS S (n := n+1)) := by
    let U (x : Seq (n+1) (Fin m)) (i : Fin (n+1)) := T (x i) ((univ.erase i).val.map x)
    have r : scoresCS S (n := n+1) = U ∘ fun x => Prod.fst ∘ x := by
      funext x i
      simp only [U,S,pull,scoresCS,Function.comp_apply,Multiset.map_map]
    rw [r]
    have a : Measurable U := Measurable.of_discrete
    exact a.comp (Measurable.of_eval fun i => measurable_fst.comp (measurable_pi_apply i))
  have ac : Q ≪ P := withDensity_absolutelyContinuous P _
  have H := h (Fin m) (n+1) t P Q K ac S hm α l u
  have de : (fun x => (Q.rnDeriv P x).toReal) = v := by
    funext x
    have b : P {x} ≠ 0 := by simp [P,flatPoint]
    have d := ae_iff_of_countable.mp (P.rnDeriv_withDensity mv.ennreal_ofReal) x b
    exact (congrArg ENNReal.toReal d).trans (ENNReal.toReal_ofReal (hp x))
  have U : P ⊗ₘ K = P.map z := by rw [Measure.compProd_const,Measure.prod_dirac]
  have V : Q ⊗ₘ K = tilt (P.map z) (v ∘ Prod.fst) := by
    unfold Q
    rw [tilt,Measure.withDensity_compProd mv.ennreal_ofReal,U]
    rfl
  have : IsProbabilityMeasure (tilt (P.map z) (v ∘ Prod.fst)) := by rw [← V]; infer_instance
  have B : {x : SampleCS (Fin m) (n+1) |
    (x t).2 ∈ bandCS S (rawCS v) t (1-α) x (x t).1} = pass t (v ∘ Prod.fst) S α :=
      Set.ext fun x => rawPass v hp t S α u x
  have r : lawCS t P Q K = testLaw t (P.map z) (tilt (P.map z) (v ∘ Prod.fst)) := by
    unfold lawCS testLaw
    rw [U,V]
  dsimp only at H
  rw [de,B,r] at H
  have m1 := fromPush z t (w := v ∘ Prod.fst) (mv.comp measurable_fst) (fun _ => hp _)
    (B := pass t (v ∘ Prod.fst) S α) (passMeas t v mv S hm α).nullMeasurableSet α H
  have cmp (i : Seq (n+1) (Fin m)) :
      bad t (v ∘ Prod.fst) (pass t (v ∘ Prod.fst) S α) (z ∘ i) =
      bad t v (pass t v T α) i := pullLaw Prod.fst z (fun _ => rfl) T v α t i
  simp_rw [cmp] at m1
  exact m1

theorem measFull {n d : ℕ} (w : (Fin d → ℝ) → ℝ) (hw : Measurable w)
    (S : Score d) (hm : Measurable (scoresCS S (n := n+1))) (α : ℝ)
    (hp : ∀ x, 0 ≤ w x) (ha : α < 1) : MeasurableSet (bandEvent n w S α) := by
  let t := Fin.last n
  have m (i : Fin (n+1)) : Measurable (fun z : Sample n d => w (z i).1) :=
    hw.comp (measurable_fst.comp (measurable_pi_apply i))
  have s := Finset.measurable_fun_sum (f := fun i (z : Sample n d) => w (z i).1)
    univ (fun i _ => m i)
  have e : bandEvent n w S α =
      {z : Sample n d | 0 < ∑ i, w (z i).1} ∩ pass t (fun x => w x.1) S α := by
    apply Set.ext
    intro z
    rw [Set.mem_inter_iff]
    constructor
    · intro hz
      have h : 0 < ∑ i, w (z i).1 := hz.1
      exact ⟨h,(rawPass w hp t S α ha z).mp ((same_band w S α z hp ha h).mpr hz)⟩
    · rintro ⟨h,d⟩
      exact (same_band w S α z hp ha h).mp ((rawPass w hp t S α ha z).mpr d)
  rw [e]
  exact (measurableSet_lt (show Measurable (fun _ : Sample n d => (0 : ℝ)) from measurable_const) s).inter
    (passMeas t w hw S hm α)

theorem finiteSecond (h : Audit.A10732s1.claim_1) : FiniteLaw := by
  intro n m nm v hp e T α l u
  let z : Fin m → Obs 1 := fun i => (fun _ => (i.val : ℝ),0)
  let decode : (Fin 1 → ℝ) → Fin m := fun r => Fin.ofNat m ⌊r 0⌋₊
  let g : Obs 1 → Fin m := decode ∘ Prod.fst
  have dg : Function.LeftInverse g z := by
    intro i
    apply Fin.ext
    change (Fin.ofNat m ⌊(i.val : ℝ)⌋₊).val = i.val
    rw [Nat.floor_natCast]
    exact Nat.mod_eq_of_lt i.isLt
  let w := v ∘ decode
  have md : Measurable decode := (show Measurable (Fin.ofNat m) from Measurable.of_discrete).comp
    (show Measurable (fun x : Fin 1 → ℝ => ⌊x 0⌋₊) from (measurable_pi_apply _).nat_floor)
  have mw : Measurable w := (show Measurable v from Measurable.of_discrete).comp md
  have wp (x) : 0 ≤ w x := hp _
  let S := pull g T
  let t := Fin.last n
  let P := (flat m).map z
  have mz : Measurable z := Measurable.of_discrete
  have pm : IsProbabilityMeasure P := by constructor; simp [P,Measure.map_apply mz]
  have weight : Measurable (v ∘ g) := mw.comp measurable_fst
  have nu : IsProbabilityMeasure (tilt P (v ∘ g)) := by
    apply normalized z weight (fun _ => hp _)
    simpa only [Function.comp_apply,dg _] using e
  have hm : Measurable (scoresCS S (n := n+1)) := by
    let U (x : Seq (n+1) (Fin m)) (i : Fin (n+1)) := T (x i) ((univ.erase i).val.map x)
    have r : scoresCS S (n := n+1) = U ∘ fun x => g ∘ x := by
      funext x i
      simp only [U,S,pull,scoresCS,Function.comp_apply,Multiset.map_map]
    rw [r]
    have a : Measurable U := Measurable.of_discrete
    exact a.comp (Measurable.of_eval fun i =>
      (md.comp measurable_fst).comp (measurable_pi_apply i))
  have hb := measFull w mw S hm α wp u
  have H := h n 1 P w mw wp nu S α l u hb.nullMeasurableSet
  have b := fromPush z t (w := v ∘ g) weight (fun _ => hp _)
    (B := bandEvent n w S α) hb.nullMeasurableSet α H
  have cmp (i : Seq (n+1) (Fin m)) :
      bad t (v ∘ g) (bandEvent n w S α) (z ∘ i) = bad t v (pass t v T α) i :=
    (badBand w S α (z ∘ i) wp u).trans (pullLaw g z dg T v α t i)
  simp_rw [cmp] at b
  simpa only [Function.comp_apply,dg _] using b

theorem solution : Audit.A10732.claim_1 ↔ Audit.A10732s1.claim_1 :=
  ⟨fun h => empiricalSecond (toEmpirical (finiteFirst h)),
   fun h => empiricalFirst (toEmpirical (finiteSecond h))⟩

end Sub.S11139
