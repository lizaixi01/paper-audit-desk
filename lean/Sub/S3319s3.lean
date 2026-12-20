import Mathlib
import Audit.A3319
import Audit.A3319s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3319s3

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3319.claim_3 ↔ Audit.A3319s3.claim_1 := Iff.rfl

end Sub.S3319s3
