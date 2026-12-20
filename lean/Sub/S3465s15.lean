import Mathlib
import Audit.A3465
import Audit.A3465s15

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3465s15

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3465.claim_15 ↔ Audit.A3465s15.claim_1 := Iff.rfl

end Sub.S3465s15
