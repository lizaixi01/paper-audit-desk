import Mathlib
import Audit.A4421
import Audit.A4421s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4421s3

theorem solution : Audit.A4421.claim_3 ↔ Audit.A4421s3.claim_1 := by
  try unfold Audit.A4421.claim_3 Audit.A4421s3.claim_1
  grind

end Sub.S4421s3
