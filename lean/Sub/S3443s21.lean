import Mathlib
import Audit.A3443
import Audit.A3443s21

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3443s21

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3443.claim_21 ↔ Audit.A3443s21.claim_1 := Iff.rfl

end Sub.S3443s21
