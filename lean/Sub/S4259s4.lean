import Mathlib
import Audit.A4259
import Audit.A4259s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4259s4

set_option maxHeartbeats 100000 in
theorem solution : Audit.A4259.claim_4 ↔ Audit.A4259s4.claim_1 := by
  rfl

end Sub.S4259s4
