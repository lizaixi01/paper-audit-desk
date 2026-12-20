import Mathlib
import Audit.A1736
import Audit.A1736s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S1736s1

set_option maxHeartbeats 100000 in
theorem solution : Audit.A1736.claim_1 ↔ Audit.A1736s1.claim_1 := Iff.rfl

end Sub.S1736s1
