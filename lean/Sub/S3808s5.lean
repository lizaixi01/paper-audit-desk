import Mathlib
import Audit.A3808
import Audit.A3808s5

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3808s5

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3808.claim_5 ↔ Audit.A3808s5.claim_1 := Iff.rfl

end Sub.S3808s5
