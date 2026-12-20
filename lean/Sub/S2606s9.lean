import Mathlib
import Audit.A2606
import Audit.A2606s9

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2606s9

set_option maxHeartbeats 100000 in
theorem solution : Audit.A2606.claim_9 ↔ Audit.A2606s9.claim_1 := Iff.rfl

end Sub.S2606s9
