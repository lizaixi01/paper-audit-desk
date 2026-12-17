import Mathlib
import Audit.A4028
import Audit.A4028s10

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4028s10

theorem solution : Audit.A4028.claim_10 ↔ Audit.A4028s10.claim_1 := by
  try unfold Audit.A4028.claim_10 Audit.A4028s10.claim_1
  rfl

end Sub.S4028s10
