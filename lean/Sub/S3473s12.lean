import Mathlib
import Audit.A3473
import Audit.A3473s12

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3473s12

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3473.claim_12 ↔ Audit.A3473s12.claim_1 := Iff.rfl

end Sub.S3473s12
