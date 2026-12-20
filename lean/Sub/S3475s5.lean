import Mathlib
import Audit.A3475
import Audit.A3475s5

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3475s5

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3475.claim_5 ↔ Audit.A3475s5.claim_1 := Iff.rfl

end Sub.S3475s5
