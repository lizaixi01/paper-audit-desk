import Mathlib
import Audit.A1892
import Audit.A1892s4

set_option autoImplicit false

namespace Sub.S1892s4

theorem solution : Audit.A1892.claim_4 ↔ Audit.A1892s4.claim_1 := by
  have hA : ¬ Audit.A1892.claim_4 := by
    intro h
    have hc := h 2 3 (by norm_num) (by norm_num) (by norm_num)
    have e1 : Audit.A1892.degreeProduct 3 (Audit.A1892.pathEdge 2) = 8 := by decide
    have e2 : (3 - 1) * ((Audit.A1892.shortFactors 2 3).map (· ^ 2)).prod = 2 := by decide
    rw [e1, e2] at hc
    norm_num at hc
  have hB : ¬ Audit.A1892s4.claim_1 := by
    intro h
    have hc := h 3 2 1 (by norm_num) (by norm_num) (by norm_num) rfl (by norm_num) (by norm_num)
    have d0 : Audit.A1892s4.kPathDegree 3 2 0 = 2 := by decide
    have d1 : Audit.A1892s4.kPathDegree 3 2 1 = 2 := by decide
    have d2 : Audit.A1892s4.kPathDegree 3 2 2 = 2 := by decide
    have hempty : Finset.Icc 2 (3 - 2) = (∅ : Finset ℕ) := by
      ext x
      simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]
      omega
    unfold Audit.A1892s4.firstGenMultZagrebKPath at hc
    rw [Fin.prod_univ_three, d0, d1, d2, hempty] at hc
    simp only [Finset.prod_empty, Real.rpow_one, mul_one] at hc
    norm_num at hc
  exact ⟨fun h => absurd h hA, fun h => absurd h hB⟩

end Sub.S1892s4
