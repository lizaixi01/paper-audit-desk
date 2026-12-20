import Mathlib
import Audit.A3140
import Audit.A3140s6

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3140s6

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3140.claim_6 ↔ Audit.A3140s6.claim_1 := Iff.rfl

end Sub.S3140s6
