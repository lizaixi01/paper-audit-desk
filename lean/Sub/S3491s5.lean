import Mathlib
import Audit.A3491
import Audit.A3491s5

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3491s5

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3491.claim_5 ↔ Audit.A3491s5.claim_1 := Iff.rfl

end Sub.S3491s5
