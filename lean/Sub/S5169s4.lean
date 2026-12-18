import Audit.A5169
import Audit.A5169s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5169s4

set_option maxHeartbeats 100000 in
theorem solution : Audit.A5169.claim_4 ↔ Audit.A5169s4.claim_1 := by
  rfl

end Sub.S5169s4
