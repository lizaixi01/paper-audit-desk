import Mathlib
import Audit.A2514
import Audit.A2514s5

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2514s5

set_option maxHeartbeats 100000 in
theorem solution : Audit.A2514.claim_5 ↔ Audit.A2514s5.claim_1 := Iff.rfl

end Sub.S2514s5
