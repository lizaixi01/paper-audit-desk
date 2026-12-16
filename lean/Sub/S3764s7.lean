import Mathlib
import Audit.A3764
import Audit.A3764s7

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3764s7

open scoped BigOperators

private lemma stateMarginal_eq_DistIter {S : Type} [Fintype S] (d0 : S → ℝ) (P : S → S → ℝ)
    (n : ℕ) :
    Audit.A3764s7.stateMarginal S d0 P n = Audit.A3764.DistIter d0 P n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (fun s' => ∑ s, Audit.A3764s7.stateMarginal S d0 P n s * P s s') =
      Audit.A3764.PushDist (Audit.A3764.DistIter d0 P n) P
    rw [ih]
    rfl

private lemma discountedStateDist_eq_DiscountedOccupancy {S A : Type} [Fintype S] [Fintype A]
    (M : Audit.A3764.MDPStruct S A) (π : S → A → ℝ) (d0 : S → ℝ) (γ : ℝ) :
    Audit.A3764s7.discountedStateDist S γ d0 (Audit.A3764s7.policyKernel S A M.trans π) =
      Audit.A3764.DiscountedOccupancy M π d0 γ := by
  funext s
  unfold Audit.A3764s7.discountedStateDist Audit.A3764.DiscountedOccupancy
  congr 1
  refine tsum_congr (fun n => ?_)
  have hP : Audit.A3764s7.policyKernel S A M.trans π = Audit.A3764.PolicyKernel M π := rfl
  rw [hP, stateMarginal_eq_DistIter]

private lemma distIter_nonneg_and_sum {S A : Type} [Fintype S] [Fintype A]
    (M : Audit.A3764.MDPStruct S A) (π : S → A → ℝ) (d0 : S → ℝ)
    (hd0 : Audit.A3764.IsStateDist d0) (hπ : Audit.A3764.IsPolicyFamily π) (n : ℕ) :
    (∀ s, 0 ≤ Audit.A3764.DistIter d0 (Audit.A3764.PolicyKernel M π) n s) ∧
      ∑ s, Audit.A3764.DistIter d0 (Audit.A3764.PolicyKernel M π) n s = 1 := by
  induction n with
  | zero => exact hd0
  | succ n ih =>
    rcases ih with ⟨ih_nonneg, ih_sum⟩
    have hK_nonneg : ∀ s s', 0 ≤ Audit.A3764.PolicyKernel M π s s' := by
      intro s s'
      exact Finset.sum_nonneg (fun a _ => mul_nonneg ((hπ s).1 a) (M.trans_nonneg s a s'))
    have hK_sum : ∀ s, ∑ s', Audit.A3764.PolicyKernel M π s s' = 1 := by
      intro s
      unfold Audit.A3764.PolicyKernel
      rw [Finset.sum_comm]
      calc
        ∑ a, ∑ s', π s a * M.trans s a s'
            = ∑ a, π s a * ∑ s', M.trans s a s' := by
              refine Finset.sum_congr rfl (fun a _ => ?_)
              rw [← Finset.mul_sum]
        _ = ∑ a, π s a * 1 := by
              refine Finset.sum_congr rfl (fun a _ => ?_)
              rw [M.trans_sum s a]
        _ = 1 := by
              simp [(hπ s).2]
    constructor
    · intro s'
      exact Finset.sum_nonneg (fun s _ => mul_nonneg (ih_nonneg s) (hK_nonneg s s'))
    · change ∑ s', ∑ s, Audit.A3764.DistIter d0 (Audit.A3764.PolicyKernel M π) n s *
        Audit.A3764.PolicyKernel M π s s' = 1
      rw [Finset.sum_comm]
      calc
        ∑ s, ∑ s', Audit.A3764.DistIter d0 (Audit.A3764.PolicyKernel M π) n s *
            Audit.A3764.PolicyKernel M π s s'
            = ∑ s, Audit.A3764.DistIter d0 (Audit.A3764.PolicyKernel M π) n s *
                ∑ s', Audit.A3764.PolicyKernel M π s s' := by
              refine Finset.sum_congr rfl (fun s _ => ?_)
              rw [← Finset.mul_sum]
        _ = ∑ s, Audit.A3764.DistIter d0 (Audit.A3764.PolicyKernel M π) n s * 1 := by
              refine Finset.sum_congr rfl (fun s _ => ?_)
              rw [hK_sum s]
        _ = 1 := by
              simp [ih_sum]

private lemma summable_gamma_distIter {S A : Type} [Fintype S] [Fintype A]
    (M : Audit.A3764.MDPStruct S A) (π : S → A → ℝ) (d0 : S → ℝ) (γ : ℝ)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hd0 : Audit.A3764.IsStateDist d0)
    (hπ : Audit.A3764.IsPolicyFamily π) (s : S) :
    Summable (fun n : ℕ => γ ^ n * Audit.A3764.DistIter d0 (Audit.A3764.PolicyKernel M π) n s) := by
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
    (summable_geometric_of_lt_one (le_of_lt hγ0) hγ1)
  · have h := (distIter_nonneg_and_sum M π d0 hd0 hπ n).1 s
    exact mul_nonneg (pow_nonneg (le_of_lt hγ0) n) h
  · have h := distIter_nonneg_and_sum M π d0 hd0 hπ n
    have hle1 : Audit.A3764.DistIter d0 (Audit.A3764.PolicyKernel M π) n s ≤ 1 := by
      calc
        Audit.A3764.DistIter d0 (Audit.A3764.PolicyKernel M π) n s
            ≤ ∑ s', Audit.A3764.DistIter d0 (Audit.A3764.PolicyKernel M π) n s' :=
              Finset.single_le_sum (fun s' _ => h.1 s') (Finset.mem_univ s)
        _ = 1 := h.2
    exact mul_le_of_le_one_right (pow_nonneg (le_of_lt hγ0) n) hle1

private lemma returnJ_eq_DiscountedReturn {S A : Type} [Fintype S] [Fintype A]
    (M : Audit.A3764.MDPStruct S A) (π : S → A → ℝ) (d0 : S → ℝ) (γ : ℝ)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hd0 : Audit.A3764.IsStateDist d0)
    (hπ : Audit.A3764.IsPolicyFamily π) :
    Audit.A3764s7.returnJ S A γ d0 M.trans M.reward π =
      Audit.A3764.DiscountedReturn M π d0 γ := by
  unfold Audit.A3764s7.returnJ Audit.A3764s7.expectedReward Audit.A3764.DiscountedReturn
  rw [discountedStateDist_eq_DiscountedOccupancy]
  unfold Audit.A3764.DiscountedOccupancy
  have h1γ : 1 - γ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hγ1)
  have hsum : ∀ s : S, Summable (fun n : ℕ =>
      γ ^ n * Audit.A3764.DistIter d0 (Audit.A3764.PolicyKernel M π) n s *
        Audit.A3764.PolicyReward M π s) :=
    fun s => (summable_gamma_distIter M π d0 γ hγ0 hγ1 hd0 hπ s).mul_right _
  calc
    1 / (1 - γ) *
        ∑ s, (1 - γ) * (∑' n : ℕ, γ ^ n * Audit.A3764.DistIter d0 (Audit.A3764.PolicyKernel M π) n s) *
          ∑ a, π s a * M.reward s a
        = 1 / (1 - γ) * ((1 - γ) *
            ∑ s, (∑' n : ℕ, γ ^ n * Audit.A3764.DistIter d0 (Audit.A3764.PolicyKernel M π) n s) *
              Audit.A3764.PolicyReward M π s) := by
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun s _ => ?_)
          change (1 - γ) * (∑' n : ℕ, γ ^ n * Audit.A3764.DistIter d0 (Audit.A3764.PolicyKernel M π) n s) *
              Audit.A3764.PolicyReward M π s =
            (1 - γ) * ((∑' n : ℕ, γ ^ n * Audit.A3764.DistIter d0 (Audit.A3764.PolicyKernel M π) n s) *
              Audit.A3764.PolicyReward M π s)
          ring
    _ = ∑ s, (∑' n : ℕ, γ ^ n * Audit.A3764.DistIter d0 (Audit.A3764.PolicyKernel M π) n s) *
          Audit.A3764.PolicyReward M π s := by
          rw [← mul_assoc, one_div_mul_cancel h1γ, one_mul]
    _ = ∑ s, ∑' n : ℕ, γ ^ n * Audit.A3764.DistIter d0 (Audit.A3764.PolicyKernel M π) n s *
          Audit.A3764.PolicyReward M π s := by
          refine Finset.sum_congr rfl (fun s _ => ?_)
          rw [← tsum_mul_right]
    _ = ∑' n : ℕ, ∑ s, γ ^ n * Audit.A3764.DistIter d0 (Audit.A3764.PolicyKernel M π) n s *
          Audit.A3764.PolicyReward M π s := by
          rw [Summable.tsum_finsetSum (fun s _ => hsum s)]
    _ = ∑' n : ℕ, γ ^ n * ∑ s, Audit.A3764.DistIter d0 (Audit.A3764.PolicyKernel M π) n s *
          Audit.A3764.PolicyReward M π s := by
          refine tsum_congr (fun n => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun s _ => ?_)
          ring

private lemma cqlObjective_eq_CQLPenalizedObjective {S A : Type} [Fintype S] [Fintype A]
    (M : Audit.A3764.MDPStruct S A) (π β : S → A → ℝ) (d0 : S → ℝ) (γ α : ℝ)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hd0 : Audit.A3764.IsStateDist d0)
    (hπ : Audit.A3764.IsPolicyFamily π) :
    Audit.A3764s7.cqlObjective S A γ α d0 M.trans M.reward β π =
      Audit.A3764.CQLPenalizedObjective M π β d0 γ α := by
  unfold Audit.A3764s7.cqlObjective Audit.A3764.CQLPenalizedObjective
  rw [returnJ_eq_DiscountedReturn M π d0 γ hγ0 hγ1 hd0 hπ]
  rw [discountedStateDist_eq_DiscountedOccupancy]
  have hD : Audit.A3764s7.DCQL S A π β = Audit.A3764.CQLStatePenaltySelf π β := rfl
  rw [hD, mul_one_div]

private lemma sum_countSAS_eq_countSA {S A : Type} [Fintype S] [DecidableEq S] [DecidableEq A]
    (D : Audit.A3764s7.Dataset S A) (s : S) (a : A) :
    ∑ s' : S, Audit.A3764s7.countSAS S A D s a s' = Audit.A3764s7.countSA S A D s a := by
  unfold Audit.A3764s7.countSAS Audit.A3764s7.countSA
  induction D with
  | nil => simp
  | cons t D ih =>
    simp only [List.filter_cons, decide_eq_true_eq]
    by_cases h : t.1 = s ∧ t.2.1 = a
    · have h1 : (∑ s' : S, ((if t.1 = s ∧ t.2.1 = a ∧ t.2.2.2 = s' then
          t :: D.filter (fun t => decide (t.1 = s ∧ t.2.1 = a ∧ t.2.2.2 = s'))
        else D.filter (fun t => decide (t.1 = s ∧ t.2.1 = a ∧ t.2.2.2 = s'))).length)) =
        (∑ s' : S, (D.filter (fun t => decide (t.1 = s ∧ t.2.1 = a ∧ t.2.2.2 = s'))).length) + 1 := by
        have hstep : ∀ s' : S,
            (if t.1 = s ∧ t.2.1 = a ∧ t.2.2.2 = s' then
              t :: D.filter (fun t => decide (t.1 = s ∧ t.2.1 = a ∧ t.2.2.2 = s'))
            else D.filter (fun t => decide (t.1 = s ∧ t.2.1 = a ∧ t.2.2.2 = s'))).length =
            (D.filter (fun t => decide (t.1 = s ∧ t.2.1 = a ∧ t.2.2.2 = s'))).length +
              if t.2.2.2 = s' then 1 else 0 := by
          intro s'
          by_cases hs' : t.2.2.2 = s'
          · simp [h, hs']
          · simp [h, hs']
        simp_rw [hstep, Finset.sum_add_distrib]
        simp
      rw [h1, ih]
      simp [h]
    · have hstep : ∀ s' : S,
          (if t.1 = s ∧ t.2.1 = a ∧ t.2.2.2 = s' then
            t :: D.filter (fun t => decide (t.1 = s ∧ t.2.1 = a ∧ t.2.2.2 = s'))
          else D.filter (fun t => decide (t.1 = s ∧ t.2.1 = a ∧ t.2.2.2 = s'))).length =
          (D.filter (fun t => decide (t.1 = s ∧ t.2.1 = a ∧ t.2.2.2 = s'))).length := by
        intro s'
        have h' : ¬(t.1 = s ∧ t.2.1 = a ∧ t.2.2.2 = s') := fun hx => h ⟨hx.1, hx.2.1⟩
        simp [h']
      simp_rw [hstep]
      rw [ih]
      simp [h]

private lemma sum_countSA_eq_countS {S A : Type} [Fintype A] [DecidableEq S] [DecidableEq A]
    (D : Audit.A3764s7.Dataset S A) (s : S) :
    ∑ a : A, Audit.A3764s7.countSA S A D s a = Audit.A3764s7.countS S A D s := by
  unfold Audit.A3764s7.countSA Audit.A3764s7.countS
  induction D with
  | nil => simp
  | cons t D ih =>
    simp only [List.filter_cons, decide_eq_true_eq]
    by_cases h : t.1 = s
    · have h1 : (∑ a : A, ((if t.1 = s ∧ t.2.1 = a then
          t :: D.filter (fun t => decide (t.1 = s ∧ t.2.1 = a))
        else D.filter (fun t => decide (t.1 = s ∧ t.2.1 = a))).length)) =
        (∑ a : A, (D.filter (fun t => decide (t.1 = s ∧ t.2.1 = a))).length) + 1 := by
        have hstep : ∀ a : A,
            (if t.1 = s ∧ t.2.1 = a then
              t :: D.filter (fun t => decide (t.1 = s ∧ t.2.1 = a))
            else D.filter (fun t => decide (t.1 = s ∧ t.2.1 = a))).length =
            (D.filter (fun t => decide (t.1 = s ∧ t.2.1 = a))).length +
              if t.2.1 = a then 1 else 0 := by
          intro a
          by_cases ha : t.2.1 = a
          · simp [h, ha]
          · simp [h, ha]
        simp_rw [hstep, Finset.sum_add_distrib]
        simp
      rw [h1, ih]
      simp [h]
    · have hstep : ∀ a : A,
          (if t.1 = s ∧ t.2.1 = a then
            t :: D.filter (fun t => decide (t.1 = s ∧ t.2.1 = a))
          else D.filter (fun t => decide (t.1 = s ∧ t.2.1 = a))).length =
          (D.filter (fun t => decide (t.1 = s ∧ t.2.1 = a))).length := by
        intro a
        have h' : ¬(t.1 = s ∧ t.2.1 = a) := fun hx => h hx.1
        simp [h']
      simp_rw [hstep]
      rw [ih]
      simp [h]

private lemma sum_fin_list_map {α : Type} (l : List α) (f : α → ℝ) :
    (∑ i : Fin l.length, f (l.get i)) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons, Fin.sum_univ_succ, List.map_cons, List.sum_cons,
      List.get_eq_getElem, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
      List.getElem_cons_succ]
    congr 1

private lemma sum_fin_list_ite {α S : Type} [DecidableEq S] (l : List α) (g : α → S) (s' : S) :
    (∑ i : Fin l.length, if g (l.get i) = s' then (1 : ℝ) else 0) =
      ((l.filter (fun x => g x = s')).length : ℝ) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons, Fin.sum_univ_succ, List.filter_cons, decide_eq_true_eq,
      List.get_eq_getElem, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
      List.getElem_cons_succ]
    simp only [List.get_eq_getElem] at ih
    by_cases hx : g x = s'
    · simp only [hx, ite_true, List.length_cons, Nat.cast_add, Nat.cast_one]
      rw [← ih]
      ring
    · simp only [hx, ite_false, zero_add]
      exact ih

private lemma filter_flatMap_eq_of_nodup {S A : Type} [DecidableEq S] [DecidableEq A]
    (L : List (S × A)) (f : S × A → List (S × A × ℝ × S))
    (hf : ∀ p t, t ∈ f p → t.1 = p.1 ∧ t.2.1 = p.2)
    (s : S) (a : A) :
    (L.Nodup → (s, a) ∈ L →
      (L.flatMap f).filter (fun t => t.1 = s ∧ t.2.1 = a) = f (s, a)) ∧
    ((s, a) ∉ L →
      (L.flatMap f).filter (fun t => t.1 = s ∧ t.2.1 = a) = []) := by
  induction L with
  | nil =>
    constructor
    · intro _ hmem
      simp at hmem
    · intro _
      simp
  | cons p L ih =>
    constructor
    · intro hnd hmem
      rw [List.nodup_cons] at hnd
      rw [List.flatMap_cons, List.filter_append]
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · have h1 : (f (s, a)).filter (fun t => t.1 = s ∧ t.2.1 = a) = f (s, a) := by
          rw [List.filter_eq_self]
          intro t ht
          simp [hf (s, a) t ht]
        have h2 : (L.flatMap f).filter (fun t => t.1 = s ∧ t.2.1 = a) = [] :=
          ih.2 hnd.1
        rw [h1, h2, List.append_nil]
      · have hne : p ≠ (s, a) := fun h => hnd.1 (h ▸ hmem')
        have h1 : (f p).filter (fun t => t.1 = s ∧ t.2.1 = a) = [] := by
          simp only [List.filter_eq_nil_iff, decide_eq_true_eq, not_and]
          intro t ht h1 h2
          have hpt := hf p t ht
          exact hne (Prod.ext (hpt.1.symm.trans h1) (hpt.2.symm.trans h2))
        have h2 : (L.flatMap f).filter (fun t => t.1 = s ∧ t.2.1 = a) = f (s, a) :=
          ih.1 hnd.2 hmem'
        rw [h1, h2, List.nil_append]
    · intro hnmem
      rw [List.flatMap_cons, List.filter_append]
      have hne : p ≠ (s, a) := fun h => hnmem (h ▸ List.mem_cons.mpr (Or.inl rfl))
      have hnmem' : (s, a) ∉ L := fun h => hnmem (List.mem_cons_of_mem _ h)
      have h1 : (f p).filter (fun t => t.1 = s ∧ t.2.1 = a) = [] := by
        simp only [List.filter_eq_nil_iff, decide_eq_true_eq, not_and]
        intro t ht h1 h2
        have hpt := hf p t ht
        exact hne (Prod.ext (hpt.1.symm.trans h1) (hpt.2.symm.trans h2))
      rw [h1, ih.2 hnmem', List.nil_append]

private lemma sum_finRange_map {n : ℕ} (f : Fin n → ℝ) :
    ((List.finRange n).map f).sum = ∑ i : Fin n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map, Fin.sum_univ_succ]
    congr 1

private lemma length_filter_finRange {n : ℕ} {S : Type} [DecidableEq S]
    (g : Fin n → S) (s' : S) :
    (((List.finRange n).filter (fun i => g i = s')).length : ℝ) =
      ∑ i : Fin n, if g i = s' then (1 : ℝ) else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.finRange_succ, List.filter_cons, decide_eq_true_eq, Fin.sum_univ_succ]
    have hmap : ((List.finRange n).map Fin.succ).filter (fun i => g i = s') =
        ((List.finRange n).filter (fun i => g i.succ = s')).map Fin.succ := by
      simp only [List.filter_map, Function.comp_def]
    by_cases hx : g 0 = s'
    · simp only [hx, ite_true, List.length_cons, hmap, List.length_map, Nat.cast_add, Nat.cast_one]
      linarith [ih (fun i => g i.succ)]
    · simp only [hx, ite_false, hmap, List.length_map, zero_add]
      exact ih (fun i => g i.succ)

theorem solution : Audit.A3764.claim_7 ↔ Audit.A3764s7.claim_1 := by
  constructor
  · intro h7
    intro S A _ _ _ _ γ Rmax α δ Cr CT d0 T r πβ D πstar
    intro hγ0 hγ1 _ _ hα hRmax hT hd0 hπβ hcS hβpos hCr hCT hCQL
    haveI : Nonempty S := by
      by_contra h
      rw [not_nonempty_iff] at h
      have h1 := hd0.2
      simp [Finset.univ_eq_empty] at h1
    haveI : Nonempty A := by
      obtain ⟨s0⟩ := ‹Nonempty S›
      by_contra h
      rw [not_nonempty_iff] at h
      have h1 := hπβ.2 s0
      simp [Finset.univ_eq_empty] at h1
    have hcSA_pos : ∀ s a, 0 < Audit.A3764s7.countSA S A D s a := by
      intro s a
      have h1 := hβpos s a
      unfold Audit.A3764s7.empiricalBehavior at h1
      have hS_pos : (0 : ℝ) < (Audit.A3764s7.countS S A D s : ℝ) := Nat.cast_pos.mpr (hcS s)
      have hSA_pos : (0 : ℝ) < (Audit.A3764s7.countSA S A D s a : ℝ) :=
        (div_pos_iff.mp h1).elim (fun hx => hx.1) (fun hx => absurd hS_pos (not_lt.mpr (le_of_lt hx.2)))
      exact Nat.cast_pos.mp hSA_pos
    have hRmax0 : 0 ≤ Rmax := by
      obtain ⟨s0⟩ := ‹Nonempty S›
      obtain ⟨a0⟩ := ‹Nonempty A›
      exact le_trans (abs_nonneg (r s0 a0)) (hRmax s0 a0)
    have hCr0 : 0 ≤ Cr := by
      obtain ⟨s0⟩ := ‹Nonempty S›
      obtain ⟨a0⟩ := ‹Nonempty A›
      have h1 := hCr s0 a0 (hcSA_pos s0 a0)
      have hsq : 0 < Real.sqrt (Audit.A3764s7.countSA S A D s0 a0 : ℝ) :=
        Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hcSA_pos s0 a0))
      have hle : 0 ≤ Cr / Real.sqrt (Audit.A3764s7.countSA S A D s0 a0 : ℝ) :=
        le_trans (abs_nonneg _) h1
      exact (div_nonneg_iff.mp hle).elim (fun hx => hx.1)
        (fun hx => absurd hsq (not_lt.mpr hx.2))
    have hCT0 : 0 ≤ CT := by
      obtain ⟨s0⟩ := ‹Nonempty S›
      obtain ⟨a0⟩ := ‹Nonempty A›
      have h1 := hCT s0 a0 (hcSA_pos s0 a0)
      have hsq : 0 < Real.sqrt (Audit.A3764s7.countSA S A D s0 a0 : ℝ) :=
        Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hcSA_pos s0 a0))
      have hle : 0 ≤ CT / Real.sqrt (Audit.A3764s7.countSA S A D s0 a0 : ℝ) :=
        le_trans (Finset.sum_nonneg (fun s' _ => abs_nonneg _)) h1
      exact (div_nonneg_iff.mp hle).elim (fun hx => hx.1)
        (fun hx => absurd hsq (not_lt.mpr hx.2))
    let M : Audit.A3764.MDPStruct S A :=
      { reward := r
        trans := T
        trans_nonneg := hT.1
        trans_sum := hT.2 }
    let Mhat : Audit.A3764.MDPStruct S A :=
      { reward := Audit.A3764s7.empiricalReward S A D
        trans := Audit.A3764s7.empiricalTransition S A D
        trans_nonneg := fun s a s' => by
          unfold Audit.A3764s7.empiricalTransition
          positivity
        trans_sum := fun s a => by
          unfold Audit.A3764s7.empiricalTransition
          rw [← Finset.sum_div, ← Nat.cast_sum, sum_countSAS_eq_countSA]
          have hpos : (Audit.A3764s7.countSA S A D s a : ℝ) ≠ 0 :=
            ne_of_gt (Nat.cast_pos.mpr (hcSA_pos s a))
          exact div_self hpos }
    let β := Audit.A3764s7.empiricalBehavior S A D
    have hβ_fam : Audit.A3764.IsPolicyFamily β := by
      intro s
      constructor
      · intro a
        exact le_of_lt (hβpos s a)
      · unfold β Audit.A3764s7.empiricalBehavior
        rw [← Finset.sum_div, ← Nat.cast_sum, sum_countSA_eq_countS]
        have hpos : (Audit.A3764s7.countS S A D s : ℝ) ≠ 0 :=
          ne_of_gt (Nat.cast_pos.mpr (hcS s))
        exact div_self hpos
    have hEmp : Audit.A3764.IsEmpiricalMDP Mhat (Audit.A3764s7.countSA S A D) := by
      let L : ∀ s a, List (S × A × ℝ × S) := fun s a =>
        D.filter (fun t => t.1 = s ∧ t.2.1 = a)
      refine ⟨fun s a i => ((L s a).get i).2.2.1,
              fun s a i => ((L s a).get i).2.2.2,
              hcSA_pos, ?_, ?_⟩
      · funext s a
        dsimp only [Mhat]
        unfold Audit.A3764.EmpiricalReward Audit.A3764s7.empiricalReward Audit.A3764s7.countSA
        congr 1
        dsimp only [L]
        exact (sum_fin_list_map (D.filter (fun t => t.1 = s ∧ t.2.1 = a)) (fun t => t.2.2.1)).symm
      · funext s a s'
        dsimp only [Mhat]
        unfold Audit.A3764.EmpiricalTrans Audit.A3764s7.empiricalTransition Audit.A3764s7.countSA
        congr 1
        dsimp only [L]
        rw [sum_fin_list_ite (D.filter (fun t => t.1 = s ∧ t.2.1 = a)) (fun t => t.2.2.2) s']
        congr 1
        unfold Audit.A3764s7.countSAS
        congr 1
        let D' : List (S × A × ℝ × S) := D
        change (D'.filter (fun t => t.1 = s ∧ t.2.1 = a ∧ t.2.2.2 = s')) =
          (D'.filter (fun t => t.1 = s ∧ t.2.1 = a)).filter (fun x => x.2.2.2 = s')
        rw [List.filter_filter]
        congr 1
        ext t
        by_cases h1 : t.1 = s <;> by_cases h2 : t.2.1 = a <;> by_cases h3 : t.2.2.2 = s' <;>
          simp [h1, h2, h3]
    have hβcounts : ∀ s a,
        β s a * ((∑ a', Audit.A3764s7.countSA S A D s a' : ℕ) : ℝ) =
          (Audit.A3764s7.countSA S A D s a : ℝ) := by
      intro s a
      rw [sum_countSA_eq_countS]
      unfold β Audit.A3764s7.empiricalBehavior
      have hpos : (Audit.A3764s7.countS S A D s : ℝ) ≠ 0 :=
        ne_of_gt (Nat.cast_pos.mpr (hcS s))
      exact div_mul_cancel₀ _ hpos
    have hπstar_fam : Audit.A3764.IsPolicyFamily πstar :=
      fun s => ⟨hCQL.1.1 s, hCQL.1.2 s⟩
    have hMax : Audit.A3764.Maximizes
        (Audit.A3764.CQLPenalizedObjective Mhat · β d0 γ α) πstar := by
      constructor
      · exact hπstar_fam
      · intro q hq
        dsimp only [Mhat]
        rw [← cqlObjective_eq_CQLPenalizedObjective Mhat q β d0 γ α hγ0 hγ1 hd0 hq]
        rw [← cqlObjective_eq_CQLPenalizedObjective Mhat πstar β d0 γ α hγ0 hγ1 hd0 hπstar_fam]
        exact hCQL.2 q ⟨fun s a => (hq s).1 a, fun s => (hq s).2⟩
    have hres := h7 S A M Mhat β πstar d0 γ α Cr CT Rmax (Audit.A3764s7.countSA S A D)
      hβ_fam hβpos hd0 hγ0 hγ1 hα hCr0 hCT0 hRmax0 hRmax hEmp hβcounts
      (fun s a => hCr s a (hcSA_pos s a))
      (fun s a => hCT s a (hcSA_pos s a))
      hMax
    rw [returnJ_eq_DiscountedReturn M πstar d0 γ hγ0 hγ1 hd0 hπstar_fam]
    rw [returnJ_eq_DiscountedReturn M β d0 γ hγ0 hγ1 hd0 hβ_fam]
    rw [discountedStateDist_eq_DiscountedOccupancy Mhat πstar d0 γ]
    have hD : Audit.A3764s7.DCQL S A πstar β = Audit.A3764.CQLStatePenaltySelf πstar β := rfl
    rw [hD]
    have h_eq :
        (∑ s, Audit.A3764.DiscountedOccupancy Mhat πstar d0 γ s *
          (Real.sqrt (Fintype.card A : ℝ) / Real.sqrt (Audit.A3764s7.countS S A D s : ℝ) *
            Real.sqrt (Audit.A3764.CQLStatePenaltySelf πstar β s + 1))) =
        (∑ s, Audit.A3764.DiscountedOccupancy Mhat πstar d0 γ s *
          (Real.sqrt ↑(Fintype.card A) /
            Real.sqrt ↑(∑ a, Audit.A3764s7.countSA S A D s a) *
            Real.sqrt (Audit.A3764.CQLStatePenaltySelf πstar β s + 1))) := by
      refine Finset.sum_congr rfl (fun s _ => ?_)
      rw [sum_countSA_eq_countS]
    rw [h_eq]
    have hS_eq :
        2 * (Cr / (1 - γ) + γ * Rmax * CT / (1 - γ) ^ 2) *
          ∑ s, Audit.A3764.DiscountedOccupancy Mhat πstar d0 γ s *
            (Real.sqrt ↑(Fintype.card A) /
              Real.sqrt ↑(∑ a, Audit.A3764s7.countSA S A D s a) *
              Real.sqrt (Audit.A3764.CQLStatePenaltySelf πstar β s + 1)) =
        2 * Audit.A3764.SamplingTerm M Mhat πstar β d0 γ Cr CT Rmax
          (Audit.A3764s7.countSA S A D) := by
      unfold Audit.A3764.SamplingTerm
      ring
    rw [hS_eq, mul_one_div]
    exact hres
  · intro h1
    intro S A _ _ _ _ _ M Mhat β πstar ρ γ α Cr CT Rmax counts
    intro hβ hβpos hρ hγ0 hγ1 hα _ _ _ hMreward hEmp hβcounts hrew htrans hMax
    classical
    rcases hEmp with ⟨samples, next, hcounts_pos, hMhat_r, hMhat_t⟩
    let pairList : List (S × A) :=
      (Finset.univ : Finset S).toList.product (Finset.univ : Finset A).toList
    let mkChunk : S × A → List (S × A × ℝ × S) := fun p =>
      (List.finRange (counts p.1 p.2)).map (fun i => (p.1, p.2, samples p.1 p.2 i, next p.1 p.2 i))
    let D : List (S × A × ℝ × S) := pairList.flatMap mkChunk
    have hpair_nd : pairList.Nodup :=
      List.Nodup.product (Finset.nodup_toList _) (Finset.nodup_toList _)
    have hpair_mem : ∀ s a, (s, a) ∈ pairList := fun s a =>
      List.mem_product.mpr ⟨Finset.mem_toList.mpr (Finset.mem_univ s),
        Finset.mem_toList.mpr (Finset.mem_univ a)⟩
    have hmk_prop : ∀ p t, t ∈ mkChunk p → t.1 = p.1 ∧ t.2.1 = p.2 := by
      intro p t ht
      rcases List.mem_map.mp ht with ⟨i, _, rfl⟩
      exact ⟨rfl, rfl⟩
    have hD_filter : ∀ s a,
        D.filter (fun t => t.1 = s ∧ t.2.1 = a) = mkChunk (s, a) := by
      intro s a
      exact (filter_flatMap_eq_of_nodup pairList mkChunk hmk_prop s a).1 hpair_nd (hpair_mem s a)
    have hcSA_eq : ∀ s a, Audit.A3764s7.countSA S A D s a = counts s a := by
      intro s a
      unfold Audit.A3764s7.countSA
      rw [hD_filter s a]
      simp [mkChunk]
    have hcS_eq : ∀ s, Audit.A3764s7.countS S A D s = ∑ a', counts s a' := by
      intro s
      have hsum : ∑ a' : A, Audit.A3764s7.countSA S A D s a' = Audit.A3764s7.countS S A D s :=
        sum_countSA_eq_countS D s
      rw [← hsum]
      refine Finset.sum_congr rfl (fun a' _ => hcSA_eq s a')
    have hcS_pos : ∀ s, 0 < Audit.A3764s7.countS S A D s := by
      intro s
      rw [hcS_eq s]
      obtain ⟨a0⟩ := ‹Nonempty A›
      exact lt_of_lt_of_le (hcounts_pos s a0)
        (Finset.single_le_sum (fun a _ => Nat.zero_le _) (Finset.mem_univ a0))
    have hEr_eq : Audit.A3764s7.empiricalReward S A D = Mhat.reward := by
      funext s a
      rw [hMhat_r]
      unfold Audit.A3764s7.empiricalReward Audit.A3764.EmpiricalReward
      rw [hD_filter s a, hcSA_eq s a]
      congr 1
      simp only [mkChunk, List.map_map]
      exact sum_finRange_map (samples s a)
    have hEt_eq : Audit.A3764s7.empiricalTransition S A D = Mhat.trans := by
      funext s a s'
      rw [hMhat_t]
      unfold Audit.A3764s7.empiricalTransition Audit.A3764.EmpiricalTrans
      rw [hcSA_eq s a]
      congr 1
      unfold Audit.A3764s7.countSAS
      have hflt : D.filter (fun t => t.1 = s ∧ t.2.1 = a ∧ t.2.2.2 = s') =
          (D.filter (fun t => t.1 = s ∧ t.2.1 = a)).filter (fun t => t.2.2.2 = s') := by
        rw [List.filter_filter]
        congr 1
        ext t
        by_cases h1 : t.1 = s <;> by_cases h2 : t.2.1 = a <;> by_cases h3 : t.2.2.2 = s' <;>
          simp [h1, h2, h3]
      rw [hflt, hD_filter s a]
      simp only [mkChunk, List.filter_map, List.length_map, Function.comp_def]
      exact length_filter_finRange (next s a) s'
    have hEb_eq : Audit.A3764s7.empiricalBehavior S A D = β := by
      funext s a
      unfold Audit.A3764s7.empiricalBehavior
      rw [hcSA_eq s a, hcS_eq s]
      have hpos : ((∑ a', counts s a' : ℕ) : ℝ) ≠ 0 := by
        rw [← hcS_eq s]
        exact ne_of_gt (Nat.cast_pos.mpr (hcS_pos s))
      rw [← hβcounts s a, mul_div_cancel_right₀ _ hpos]
    have hCQL : Audit.A3764s7.IsCQLPolicy S A γ α ρ
        (Audit.A3764s7.empiricalTransition S A D)
        (Audit.A3764s7.empiricalReward S A D)
        (Audit.A3764s7.empiricalBehavior S A D) πstar := by
      rw [hEt_eq, hEr_eq, hEb_eq]
      constructor
      · exact ⟨fun s a => (hMax.1 s).1 a, fun s => (hMax.1 s).2⟩
      · intro π hπ
        have hπ_fam : Audit.A3764.IsPolicyFamily π := fun s => ⟨hπ.1 s, hπ.2 s⟩
        rw [cqlObjective_eq_CQLPenalizedObjective Mhat π β ρ γ α hγ0 hγ1 hρ hπ_fam]
        rw [cqlObjective_eq_CQLPenalizedObjective Mhat πstar β ρ γ α hγ0 hγ1 hρ hMax.1]
        exact hMax.2 π hπ_fam
    have hres := h1 S A γ Rmax α (1 / 2) Cr CT ρ M.trans M.reward β D πstar
      hγ0 hγ1 (by norm_num) (by norm_num) hα hMreward ⟨M.trans_nonneg, M.trans_sum⟩
      hρ ⟨fun s a => (hβ s).1 a, fun s => (hβ s).2⟩
      hcS_pos (fun s a => by rw [hEb_eq]; exact hβpos s a)
      (fun s a _ => by rw [hEr_eq, hcSA_eq]; exact hrew s a)
      (fun s a _ => by rw [hEt_eq, hcSA_eq]; exact htrans s a)
      hCQL
    rw [hEt_eq, hEb_eq] at hres
    rw [returnJ_eq_DiscountedReturn M πstar ρ γ hγ0 hγ1 hρ hMax.1] at hres
    rw [returnJ_eq_DiscountedReturn M β ρ γ hγ0 hγ1 hρ hβ] at hres
    rw [discountedStateDist_eq_DiscountedOccupancy Mhat πstar ρ γ] at hres
    have hD : Audit.A3764s7.DCQL S A πstar β = Audit.A3764.CQLStatePenaltySelf πstar β := rfl
    rw [hD] at hres
    have hS_eq :
        2 * (Cr / (1 - γ) + γ * Rmax * CT / (1 - γ) ^ 2) *
          ∑ s, Audit.A3764.DiscountedOccupancy Mhat πstar ρ γ s *
            (Real.sqrt (Fintype.card A : ℝ) / Real.sqrt (Audit.A3764s7.countS S A D s : ℝ) *
              Real.sqrt (Audit.A3764.CQLStatePenaltySelf πstar β s + 1)) =
        2 * Audit.A3764.SamplingTerm M Mhat πstar β ρ γ Cr CT Rmax counts := by
      unfold Audit.A3764.SamplingTerm
      have hsum_eq :
          (∑ s, Audit.A3764.DiscountedOccupancy Mhat πstar ρ γ s *
            (Real.sqrt (Fintype.card A : ℝ) / Real.sqrt (Audit.A3764s7.countS S A D s : ℝ) *
              Real.sqrt (Audit.A3764.CQLStatePenaltySelf πstar β s + 1))) =
          (∑ s, Audit.A3764.DiscountedOccupancy Mhat πstar ρ γ s *
            (Real.sqrt ↑(Fintype.card A) / Real.sqrt ↑(∑ a, counts s a) *
              Real.sqrt (Audit.A3764.CQLStatePenaltySelf πstar β s + 1))) := by
        refine Finset.sum_congr rfl (fun s _ => ?_)
        rw [hcS_eq s]
      rw [hsum_eq]
      ring
    rw [hS_eq, mul_one_div] at hres
    exact hres

end Sub.S3764s7
