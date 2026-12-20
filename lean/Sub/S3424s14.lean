import Mathlib
import Audit.A3424
import Audit.A3424s14

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3424s14

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3424.claim_14 ↔ Audit.A3424s14.claim_1 := Iff.rfl

end Sub.S3424s14
