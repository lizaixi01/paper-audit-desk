import Mathlib
import Audit.A4028
import Audit.A4028s7

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4028s7

theorem solution : Audit.A4028.claim_7 ↔ Audit.A4028s7.claim_1 := by
  try unfold Audit.A4028.claim_7 Audit.A4028s7.claim_1
  rfl

end Sub.S4028s7
