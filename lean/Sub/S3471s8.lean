import Mathlib
import Audit.A3471
import Audit.A3471s8

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3471s8

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3471.claim_8 ↔ Audit.A3471s8.claim_1 := Iff.rfl

end Sub.S3471s8
