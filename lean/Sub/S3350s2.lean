import Mathlib
import Audit.A3350
import Audit.A3350s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3350s2

theorem solution : Audit.A3350.claim_2 ↔ Audit.A3350s2.claim_1 := by
  try unfold Audit.A3350.claim_2 Audit.A3350s2.claim_1
  rfl

end Sub.S3350s2
