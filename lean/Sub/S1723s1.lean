import Mathlib
import Audit.A1723
import Audit.A1723s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S1723s1

set_option maxHeartbeats 100000 in
theorem solution : Audit.A1723.claim_1 ↔ Audit.A1723s1.claim_1 := Iff.rfl

end Sub.S1723s1
