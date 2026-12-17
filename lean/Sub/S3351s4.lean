import Mathlib
import Audit.A3351
import Audit.A3351s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3351s4

theorem solution : Audit.A3351.claim_4 ↔ Audit.A3351s4.claim_1 := by
  try unfold Audit.A3351.claim_4 Audit.A3351s4.claim_1
  trivial

end Sub.S3351s4
