import Mathlib
import Audit.A2531
import Audit.A2531s12

set_option autoImplicit false

namespace Sub.S2531s12

theorem solution : Audit.A2531.claim_12 ↔ Audit.A2531s12.claim_1 := by
  constructor
  · intro h12
    exact absurd h12 Audit.A2531.refute_claim_12
  · intro h1
    exfalso
    have hS1 : Audit.A2531s12.S1 1 1 = 1 := by decide
    have hS2 : Audit.A2531s12.S1 (0 + 2) (0 + 2) = 1 := by decide
    have hf : Finset.univ.filter (fun l : Fin 2 → Fin (0 + 1) => ∑ i, (l i).val = 0) = {0} := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro _
        funext i
        apply Fin.ext
        have hi := (l i).isLt
        change (l i).val = 0
        omega
      · intro hl
        subst hl
        simp
    have hA : (∑ l ∈ Finset.univ.filter (fun l : Fin 2 → Fin (0 + 1) => ∑ i, (l i).val = 0), Audit.A2531s12.multiCoeff 0 (fun i => (l i).val) * ∏ i, Audit.A2531s12.Dlam ((l i).val) 1) = 1 := by
      rw [hf]
      norm_num [Audit.A2531s12.multiCoeff, Audit.A2531s12.Dlam, Fin.prod_univ_two, hS1]
    have hB : (∑ m ∈ Finset.range (0 + 1), (1 : ℝ) ^ m * ∑ l ∈ Finset.univ.filter (fun l : Fin 2 → Fin (m + 1) => ∑ i, (l i).val = m), Audit.A2531s12.multiCoeff m (fun i => (l i).val) * ((Audit.A2531s12.S1 (0 + 2) (m + 2) : ℝ) / Audit.A2531s12.misDenom (fun i => (l i).val)) * (((m + 2).choose 2 : ℝ) / ((0 + 2).choose 2 : ℝ))) = 1 / 2 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      rw [hf]
      norm_num [Audit.A2531s12.multiCoeff, Audit.A2531s12.misDenom, Fin.prod_univ_two, hS2]
    have h2 := (h1 0 0 2 1).2
    rw [hA, hB] at h2
    norm_num at h2

end Sub.S2531s12
