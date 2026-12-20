import Mathlib
import Audit.A3443
import Audit.A3443s22

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3443s22

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3443.claim_22 ↔ Audit.A3443s22.claim_1 := Iff.rfl

end Sub.S3443s22
