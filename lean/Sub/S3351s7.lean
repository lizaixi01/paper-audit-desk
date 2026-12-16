import Mathlib
import Audit.A3351
import Audit.A3351s7

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3351s7

theorem solution : Audit.A3351.claim_7 ↔ Audit.A3351s7.claim_1 := by
  try unfold Audit.A3351.claim_7 Audit.A3351s7.claim_1
  trivial

end Sub.S3351s7
