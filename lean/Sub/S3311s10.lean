import Mathlib
import Audit.A3311
import Audit.A3311s10

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3311s10

theorem solution : Audit.A3311.claim_10 ↔ Audit.A3311s10.claim_1 := by
  unfold Audit.A3311.claim_10 Audit.A3311s10.claim_1 Audit.A3311s10.e
  have h : Audit.A3311.excursionCountB Audit.A3311.S0B 3 =
      Audit.A3311s10.excursionCount Audit.A3311s10.exampleSteps 3 := by
    unfold Audit.A3311.excursionCountB Audit.A3311.S0B
      Audit.A3311s10.excursionCount Audit.A3311s10.exampleSteps
    decide
  rw [h]

end Sub.S3311s10
