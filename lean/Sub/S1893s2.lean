import Mathlib
import Audit.A1893
import Audit.A1893s2

set_option autoImplicit false

namespace Sub.S1893s2

theorem solution : Audit.A1893.claim_2 ↔ Audit.A1893s2.claim_1 := by
  have hnot1 : ¬ Audit.A1893.claim_2 := by
    intro h
    have h1 := h 1 (by norm_num)
    have hv1 : Audit.A1893.tangentViaDerivatives 1 = 1 := by
      simp [Audit.A1893.tangentViaDerivatives, Audit.A1893.differentiateTangentPolynomial, List.range_succ]
    have hv2 : Audit.A1893.secondPrintedSum 1 = 3 / 2 := by
      norm_num [Audit.A1893.secondPrintedSum, List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [hv1, hv2] at h1
    norm_num at h1
  have hnot2 : ¬ Audit.A1893s2.claim_1 := by
    intro h
    have h1 := h 1 (by norm_num)
    have htan : Audit.A1893s2.tangentNumber 1 = 1 := by
      have hcos : Real.cos (0 : ℝ) ≠ 0 := by simp
      have hd : HasDerivAt Real.tan (1 / Real.cos (0 : ℝ) ^ 2) 0 := Real.hasDerivAt_tan hcos
      have hderiv : deriv Real.tan 0 = 1 := by
        rw [hd.deriv]
        simp
      simp [Audit.A1893s2.tangentNumber, iteratedDeriv_one, hderiv]
    have eouter : Finset.Icc (1 : ℕ) 2 = {1, 2} := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
      omega
    have einner1 : Finset.Icc (0 : ℕ) 1 = {0, 1} := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
      omega
    have einner2 : Finset.Icc (0 : ℕ) 2 = {0, 1, 2} := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
      omega
    rw [show (2 * 1 - 1 : ℕ) = 1 from rfl, htan, show (2 * 1 : ℕ) = 2 from rfl] at h1
    norm_num [eouter, einner1, einner2, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton] at h1
  constructor
  · intro h
    exact absurd h hnot1
  · intro h
    exact absurd h hnot2

end Sub.S1893s2
