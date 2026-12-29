import Mathlib
import Audit.A10265
import Audit.A10265s67

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10265s67

theorem solution : Audit.A10265.claim_67 ↔ Audit.A10265s67.claim_1 := by
  try unfold Audit.A10265.claim_67 Audit.A10265s67.claim_1
  trivial

end Sub.S10265s67
