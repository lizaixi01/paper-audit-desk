import Mathlib
import Audit.A3555
import Audit.A3555s16

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3555s16

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3555.claim_16 ↔ Audit.A3555s16.claim_1 := Iff.rfl

end Sub.S3555s16
