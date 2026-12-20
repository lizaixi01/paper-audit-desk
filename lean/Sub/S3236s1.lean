import Mathlib
import Audit.A3236
import Audit.A3236s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3236s1

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3236.claim_1 ↔ Audit.A3236s1.claim_1 := Iff.rfl

end Sub.S3236s1
