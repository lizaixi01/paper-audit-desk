import Mathlib
import Audit.A3140
import Audit.A3140s18

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3140s18

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3140.claim_18 ↔ Audit.A3140s18.claim_1 := Iff.rfl

end Sub.S3140s18
