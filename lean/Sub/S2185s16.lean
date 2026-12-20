import Mathlib
import Audit.A2185
import Audit.A2185s16

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2185s16

set_option maxHeartbeats 100000 in
theorem solution : Audit.A2185.claim_16 ↔ Audit.A2185s16.claim_1 := Iff.rfl

end Sub.S2185s16
