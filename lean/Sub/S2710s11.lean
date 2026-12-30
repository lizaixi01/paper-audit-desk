import Mathlib
import Audit.A2710
import Audit.A2710s11

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2710s11

open Audit.A2710 Audit.A2710s11 Filter Topology

variable {n : ℕ}

theorem otLeast (P : UData n) (Y : UPlan n) (hy : Ufeasible P Y)
    (hmin : ∀ Z, Ufeasible P Z → Ucost P Y ≤ Ucost P Z) :
    sInf (otValues P.cost P.a P.b) = Ucost P Y := by
  apply IsLeast.csInf_eq
  refine ⟨⟨Y, hy.1, congrFun hy.2.1, congrFun hy.2.2, rfl⟩, ?_⟩
  rintro _ ⟨Z, hz, hr, hc, rfl⟩
  exact hmin Z ⟨hz, funext hr, funext hc⟩

theorem uotLeast (P : UData n) (t : ℝ) (X : UPlan n) (hx : Umin (Uwith P t) X) :
    sInf (uotValues P.cost P.a P.b t) = Uwith P t X := by
  apply IsLeast.csInf_eq
  refine ⟨⟨X, hx.1, rfl⟩, ?_⟩
  rintro _ ⟨Z, hz, rfl⟩
  exact hx.2 Z hz

theorem klStrict {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hne : x ≠ y) :
    0 < Ukl x y := by
  rcases hx.eq_or_lt with h | h
  · subst x
    simpa [Ukl] using hy
  have hd : y / x ≠ 1 := by
    intro e
    apply hne
    exact (one_mul x).symm.trans ((div_eq_iff h.ne').mp e).symm
  have hl := Real.log_lt_sub_one_of_pos (div_pos hy h) hd
  rw [Real.log_div hy.ne' h.ne'] at hl
  have hm := mul_lt_mul_of_pos_right hl h
  rw [mul_comm (Real.log y - Real.log x), sub_mul, div_mul_cancel₀ y h.ne', one_mul] at hm
  unfold Ukl
  rw [Real.log_div h.ne' hy.ne', ← neg_sub (Real.log y) (Real.log x), mul_neg]
  linarith only [hm]

theorem klNonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) : 0 ≤ Ukl x y := by
  by_cases h : x = y
  · subst x
    simp [Ukl, div_self hy.ne']
  exact (klStrict hx hy h).le

theorem klBound {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x ≤ Real.exp 2 * y + Ukl x y := by
  rcases le_total x (Real.exp 2 * y) with h | h
  · exact h.trans (le_add_of_nonneg_right (klNonneg hx hy))
  have he := mul_pos (Real.exp_pos 2) hy
  have hl := Real.log_le_log (Real.exp_pos 2) ((le_div_iff₀ hy).mpr h)
  rw [Real.log_exp] at hl
  unfold Ukl
  linarith [mul_le_mul_of_nonneg_left hl hx]

theorem vecNonneg {x y : UVec n} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 < y i) :
    0 ≤ UK x y :=
  Finset.sum_nonneg fun i _ => klNonneg (hx i) (hy i)

theorem vecTerm {x y : UVec n} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 < y i) (i : Fin n) :
    Ukl (x i) (y i) ≤ UK x y :=
  Finset.single_le_sum (fun j _ => klNonneg (hx j) (hy j)) (Finset.mem_univ i)

theorem vecZero {x y : UVec n} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 < y i)
    (he : UK x y = 0) : x = y := by
  funext i
  by_contra hne
  exact (not_le_of_gt (klStrict (hx i) (hy i) hne)) ((vecTerm hx hy i).trans_eq he)

theorem rowsNonneg {X : UPlan n} (hx : Uok X) : ∀ i, 0 ≤ Urows X i :=
  fun i => Finset.sum_nonneg fun j _ => hx i j

theorem colsNonneg {X : UPlan n} (hx : Uok X) : ∀ j, 0 ≤ Ucols X j :=
  fun j => Finset.sum_nonneg fun i _ => hx i j

theorem rowBound {X : UPlan n} (hx : Uok X) (i j : Fin n) : X i j ≤ Urows X i :=
  Finset.single_le_sum (fun k _ => hx i k) (Finset.mem_univ j)

theorem costNonneg (P : UData n) {X : UPlan n} (hx : Uok X) : 0 ≤ Ucost P X :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (P.pc i j) (hx i j)

noncomputable def marginalPenalty (P : UData n) (X : UPlan n) :=
  UK (Urows X) P.a + UK (Ucols X) P.b

theorem penaltyNonneg (P : UData n) {X : UPlan n} (hx : Uok X) :
    0 ≤ marginalPenalty P X :=
  add_nonneg (vecNonneg (rowsNonneg hx) P.pa) (vecNonneg (colsNonneg hx) P.pb)

theorem objectiveForm (P : UData n) (t : ℝ) (X : UPlan n) :
    Uwith P t X = Ucost P X + t * marginalPenalty P X := by
  unfold Uwith marginalPenalty
  rw [mul_add, add_assoc]

theorem klCont {y : ℝ} (hy : 0 < y) : Continuous (fun x => Ukl x y) := by
  have he : (fun x => Ukl x y) = (fun x : ℝ => x * Real.log x - x * Real.log y - x + y) := by
    funext x
    by_cases hx : x = 0
    · simp [Ukl, hx]
    · rw [Ukl, Real.log_div hx hy.ne', mul_sub]
  rw [he]
  exact ((Real.continuous_mul_log.sub (continuous_id.mul continuous_const)).sub
    continuous_id).add continuous_const

theorem vecCont (a : UVec n) (ha : ∀ i, 0 < a i) :
    Continuous (fun x : UVec n => UK x a) := by
  unfold UK
  apply continuous_finsetSum
  intro i _
  exact (klCont (ha i)).comp (continuous_apply i)

theorem rowsCont : Continuous (@Urows n) := by
  unfold Urows
  fun_prop

theorem colsCont : Continuous (@Ucols n) := by
  unfold Ucols
  fun_prop

theorem costCont (P : UData n) : Continuous (Ucost P) := by
  unfold Ucost
  fun_prop

theorem objCont (P : UData n) (t : ℝ) : Continuous (Uwith P t) := by
  have ht : Continuous (fun _ : UPlan n => t) := continuous_const
  exact ((costCont P).add (ht.mul ((vecCont P.a P.pa).comp rowsCont))).add
    (ht.mul ((vecCont P.b P.pb).comp colsCont))

theorem okClosed : IsClosed {X : UPlan n | Uok X} := by
  change IsClosed (Set.Ici (0 : UPlan n))
  exact isClosed_Ici

theorem feasibleClosed (P : UData n) : IsClosed {X | Ufeasible P X} := by
  change IsClosed ({X : UPlan n | Uok X} ∩ ({X | Urows X = P.a} ∩ {X | Ucols X = P.b}))
  exact okClosed.inter ((isClosed_eq rowsCont continuous_const).inter
    (isClosed_eq colsCont continuous_const))

set_option maxHeartbeats 1000000 in
theorem planMinimum (S : Set (UPlan n)) (F : UPlan n → ℝ)
    (hc : IsClosed S) (hf : Continuous F) (W : UPlan n) (hw : W ∈ S)
    (b : UVec n) (hb : ∀ X ∈ S, F X ≤ F W → Uok X ∧ ∀ i j, X i j ≤ b i) :
    ∃ X ∈ S, ∀ Y ∈ S, F X ≤ F Y := by
  let K := S ∩ {X | F X ≤ F W}
  have hk : IsCompact K := by
    have hbox : IsCompact (Set.Icc (0 : UPlan n) (fun i _ => b i)) := isCompact_Icc
    apply hbox.of_isClosed_subset
    · exact hc.inter (isClosed_le hf continuous_const)
    · intro X hX
      exact hb X hX.1 hX.2
  have hwk : W ∈ K := ⟨hw, show F W ≤ F W from le_rfl⟩
  obtain ⟨X, hx, hm⟩ := hk.exists_isMinOn ⟨W, hwk⟩ hf.continuousOn
  refine ⟨X, hx.1, ?_⟩
  intro Y hy
  rcases le_total (F Y) (F W) with h | h
  · exact hm (show Y ∈ K from ⟨hy, h⟩)
  · exact le_trans (show F X ≤ F W from hx.2) h

set_option maxHeartbeats 1000000 in
theorem otExists (P : UData n) (hab : (∑ i, P.a i) = ∑ j, P.b j) :
    ∃ Y, Ufeasible P Y ∧ ∀ Z, Ufeasible P Z → Ucost P Y ≤ Ucost P Z := by
  let M := ∑ i, P.a i
  have hn := P.size
  let i₀ : Fin n := ⟨0, by omega⟩
  have hm : 0 < M := lt_of_lt_of_le (P.pa i₀)
    (Finset.single_le_sum (fun i _ => (P.pa i).le) (Finset.mem_univ i₀))
  let W : UPlan n := fun i j => P.a i * P.b j / M
  have hw : Ufeasible P W := by
    refine ⟨fun i j => div_nonneg (mul_nonneg (P.pa i).le (P.pb j).le) hm.le, ?_, ?_⟩
    · funext i
      change (∑ j, P.a i * P.b j / M) = P.a i
      rw [← Finset.sum_div, ← Finset.mul_sum, ← hab]
      exact (div_eq_iff hm.ne').mpr rfl
    · funext j
      change (∑ i, P.a i * P.b j / M) = P.b j
      rw [← Finset.sum_div, ← Finset.sum_mul]
      exact (div_eq_iff hm.ne').mpr (mul_comm M (P.b j))
  refine planMinimum {X | Ufeasible P X} (Ucost P) (feasibleClosed P) (costCont P)
    W hw P.a ?_
  intro X hx _
  change Ufeasible P X at hx
  exact ⟨hx.1, fun i j => (rowBound hx.1 i j).trans_eq (congrFun hx.2.1 i)⟩

set_option maxHeartbeats 1000000 in
theorem uotExists (P : UData n) (t : ℝ) (ht : 0 < t) :
    ∃ X, Umin (Uwith P t) X := by
  have hzero : Uok (0 : UPlan n) := fun _ _ => le_rfl
  refine planMinimum {X : UPlan n | Uok X} (Uwith P t) okClosed (objCont P t)
    0 hzero (fun i => Real.exp 2 * P.a i + Uwith P t 0 / t) ?_
  intro X hx hle
  change Uok X at hx
  rw [objectiveForm P t X] at hle
  have hp : marginalPenalty P X ≤ Uwith P t 0 / t := by
    apply (le_div_iff₀ ht).mpr
    rw [mul_comm]
    exact (le_add_of_nonneg_left (costNonneg P hx)).trans hle
  refine ⟨hx, ?_⟩
  intro i j
  have hi : Ukl (Urows X i) (P.a i) ≤ marginalPenalty P X :=
    (vecTerm (rowsNonneg hx) P.pa i).trans
      (le_add_of_nonneg_right (vecNonneg (colsNonneg hx) P.pb))
  exact (rowBound hx i j).trans ((klBound (rowsNonneg hx i) (P.pa i)).trans
    (add_le_add le_rfl (hi.trans hp)))

theorem uotFamily (P : UData n) :
    ∃ X : ℝ → UPlan n, ∀ t : ℝ, 0 < t → Umin (Uwith P t) (X t) := by
  have hm : ∀ t : ℝ, ∃ W, Umin (Uwith P (if 0 < t then t else 1)) W := by
    intro t
    apply uotExists
    split
    · assumption
    · exact one_pos
  choose X hx using hm
  refine ⟨X, fun t ht => ?_⟩
  simpa only [if_pos ht] using hx t

set_option maxHeartbeats 1000000 in
theorem clusterResult (P : UData n) (Y : UPlan n)
    (hmin : ∀ W, Ufeasible P W → Ucost P Y ≤ Ucost P W)
    (X : ℝ → UPlan n) (hx : ∀ t : ℝ, 0 < t → Umin (Uwith P t) (X t))
    (hl : Tendsto (fun t => Uwith P t (X t)) atTop (𝓝 (Ucost P Y)))
    (Z : UPlan n) (hz : ∀ V ∈ 𝓝 Z, ∀ T : ℝ, ∃ t, T ≤ t ∧ X t ∈ V) :
    Ufeasible P Z ∧ Ucost P Z = Ucost P Y := by
  have hzok : Uok Z := by
    change Z ∈ {W : UPlan n | Uok W}
    rw [← (okClosed (n := n)).closure_eq]
    apply mem_closure_iff.mpr
    intro V hv hvZ
    obtain ⟨t, ht, hvX⟩ := hz V (hv.mem_nhds hvZ) 1
    exact ⟨X t, hvX, (hx t (lt_of_lt_of_le zero_lt_one ht)).1⟩
  have bound (s : ℝ) : Uwith P s Z ≤ Ucost P Y := by
    apply le_of_not_gt
    intro h
    obtain ⟨r, hr, hs⟩ := exists_between h
    have hn : {W : UPlan n | r < Uwith P s W} ∈ 𝓝 Z :=
      (isOpen_lt continuous_const (objCont P s)).mem_nhds hs
    have he : ∀ᶠ t : ℝ in atTop, Uwith P t (X t) < r :=
      hl.eventually (show ∀ᶠ x in 𝓝 (Ucost P Y), x < r from Iio_mem_nhds hr)
    obtain ⟨T, hT⟩ := eventually_atTop.1 he
    obtain ⟨t, ht, hw⟩ := hz _ hn (max T (max 1 s))
    rcases max_le_iff.mp ht with ⟨htT, ht'⟩
    rcases max_le_iff.mp ht' with ⟨ht1, hts⟩
    have hok := (hx t (lt_of_lt_of_le zero_lt_one ht1)).1
    have hv : Uwith P s (X t) ≤ Uwith P t (X t) := by
      rw [objectiveForm, objectiveForm]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hts (penaltyNonneg P hok))
    exact (not_lt_of_ge hv) ((hT t htT).trans hw)
  have hp : marginalPenalty P Z = 0 := by
    apply le_antisymm _ (penaltyNonneg P hzok)
    apply le_of_not_gt
    intro hpos
    have h := bound ((Ucost P Y - Ucost P Z + 1) / marginalPenalty P Z)
    rw [objectiveForm, div_mul_cancel₀ _ hpos.ne'] at h
    linarith
  have hf : Ufeasible P Z := by
    have ha := vecNonneg (rowsNonneg hzok) P.pa
    have hb := vecNonneg (colsNonneg hzok) P.pb
    unfold marginalPenalty at hp
    exact ⟨hzok, vecZero (rowsNonneg hzok) P.pa (by linarith),
      vecZero (colsNonneg hzok) P.pb (by linarith)⟩
  have hc := bound 0
  rw [objectiveForm, zero_mul, add_zero] at hc
  exact ⟨hf, le_antisymm hc (hmin Z hf)⟩

theorem solution : Audit.A2710.claim_11 ↔ Audit.A2710s11.claim_1 := by
  constructor
  · intro h m hm A B C ha hb hc hab
    let P : UData m := ⟨A, B, C, 1, hm, ha, hb, hc, one_pos⟩
    obtain ⟨Y, hy, hmin⟩ := otExists P hab
    obtain ⟨X, hx⟩ := uotFamily P
    change Tendsto (fun t => sInf (uotValues P.cost P.a P.b t)) atTop
      (𝓝 (sInf (otValues P.cost P.a P.b)))
    rw [otLeast P Y hy hmin]
    apply (h m P hab Y hy hmin X hx).1.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact (uotLeast P t (X t) (hx t ht)).symm
  · intro h m P hab Y hy hmin X hx
    have hv := h m P.size P.a P.b P.cost P.pa P.pb P.pc hab
    rw [otLeast P Y hy hmin] at hv
    have hl : Tendsto (fun t => Uwith P t (X t)) atTop (𝓝 (Ucost P Y)) := by
      apply hv.congr'
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      exact uotLeast P t (X t) (hx t ht)
    refine ⟨hl, ?_⟩
    intro Z hz
    exact clusterResult P Y hmin X hx hl Z hz

end Sub.S2710s11
