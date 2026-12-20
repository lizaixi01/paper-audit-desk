import Mathlib
import Audit.A3473
import Audit.A3473s11

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3473s11

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3473.claim_11 ↔ Audit.A3473s11.claim_1 := Iff.rfl

end Sub.S3473s11
