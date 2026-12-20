import Mathlib
import Audit.A3528
import Audit.A3528s12

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3528s12

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3528.claim_12 ↔ Audit.A3528s12.claim_1 := Iff.rfl

end Sub.S3528s12
