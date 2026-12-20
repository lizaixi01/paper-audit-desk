import Mathlib
import Audit.A3370
import Audit.A3370s11

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3370s11

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3370.claim_11 ↔ Audit.A3370s11.claim_1 := Iff.rfl

end Sub.S3370s11
