import Mathlib
import Audit.A1636

set_option autoImplicit false

namespace Sub.S1686

theorem solution : Audit.A1636.claim_6 := by
  intro ι s x
  classical
  revert x
  refine Finset.induction_on s ?_ ?_
  · intro x hx
    simp
  · intro a s ha ih x hx
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hxa : 2 ≤ x a := hx a (by simp [ha])
    have hs' : ∀ i ∈ s, 2 ≤ x i := by intro i hi; exact hx i (by simp [hi])
    have ih' : (∑ i ∈ s, x i) ≤ (∏ i ∈ s, x i) := ih x hs'
    by_cases hs_empty : s = ∅
    · simp [hs_empty]
    · have hprod_ge2 : (2 : ℝ) ≤ (∏ i ∈ s, x i) := by
        rcases Finset.nonempty_iff_ne_empty.mpr hs_empty with ⟨b, hb⟩
        have hb2 : 2 ≤ x b := hs' b hb
        have hrest : (1 : ℝ) ≤ (∏ i ∈ s.erase b, x i) := by
          have hle : (∏ i ∈ s.erase b, (1 : ℝ)) ≤ (∏ i ∈ s.erase b, x i) := by
            apply Finset.prod_le_prod₀
            · intro i hi; exact zero_le_one
            · intro i hi; exact le_trans (by norm_num : (1 : ℝ) ≤ 2) (hs' i (Finset.mem_of_mem_erase hi))
          simpa using hle
        rw [← Finset.prod_erase_mul _ _ hb]
        nlinarith
      nlinarith [ih']

end Sub.S1686
