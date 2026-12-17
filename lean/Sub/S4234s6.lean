import Mathlib
import Audit.A4234
import Audit.A4234s6

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4234s6

theorem solution : Audit.A4234.claim_6 ↔ Audit.A4234s6.claim_1 := by
  try unfold Audit.A4234.claim_6 Audit.A4234s6.claim_1
  rfl

end Sub.S4234s6
