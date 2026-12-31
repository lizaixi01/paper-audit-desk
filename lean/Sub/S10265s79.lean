import Mathlib
import Audit.A10265
import Audit.A10265s79

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10265s79

theorem solution : Audit.A10265.claim_79 ↔ Audit.A10265s79.claim_1 := by
  constructor
  · intro hA
    have hm : (1 : ℕ) ∈ ([1, 5, 100] : List ℕ) := by simp
    have h1 : (500 : ℕ) * 1000 = 5 * 100000 := hA 1 hm
    refine ⟨rfl, rfl, rfl,
      by norm_num [Audit.A10265s79.figure6GaussianVariance, Audit.A10265s79.figure6MatrixOrder],
      by norm_num [Audit.A10265s79.figure6GaussianEntryStdev, Audit.A10265s79.figure6MatrixOrder],
      rfl, rfl, rfl, h1, rfl, rfl, rfl,
      by norm_num [Audit.A10265s79.figure6OriginBinMiddleCount, Audit.A10265s79.figure6OriginBinPercentageMiddle, Audit.A10265s79.figure6EigenvalueCount, Audit.A10265s79.figure6RealizationCount, Audit.A10265s79.figure6EigenvaluesPerRealization, Audit.A10265s79.figure6MatrixOrder],
      by norm_num [Audit.A10265s79.figure6OriginBinRightCount, Audit.A10265s79.figure6OriginBinPercentageRight, Audit.A10265s79.figure6EigenvalueCount, Audit.A10265s79.figure6RealizationCount, Audit.A10265s79.figure6EigenvaluesPerRealization, Audit.A10265s79.figure6MatrixOrder]⟩
  · intro hB
    rcases hB with ⟨_, _, _, _, _, _, _, _, hEq, _, _, _, _, _⟩
    intro _ _
    exact hEq

end Sub.S10265s79
