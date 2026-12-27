import Mathlib
import Audit.A3345
import Audit.A3345s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3345s4

theorem solution : Audit.A3345.claim_4 ↔ Audit.A3345s4.claim_1 := by
  try unfold Audit.A3345.claim_4 Audit.A3345s4.claim_1
  rfl

end Sub.S3345s4
