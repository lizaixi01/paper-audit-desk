import Mathlib
import Audit.A3330
import Audit.A3330s5

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3330s5

theorem solution : Audit.A3330.claim_5 ↔ Audit.A3330s5.claim_1 := by
  try unfold Audit.A3330.claim_5 Audit.A3330s5.claim_1
  rfl

end Sub.S3330s5
