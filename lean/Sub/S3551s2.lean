import Mathlib
import Audit.A3551
import Audit.A3551s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3551s2

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3551.claim_2 ↔ Audit.A3551s2.claim_1 := Iff.rfl

end Sub.S3551s2
