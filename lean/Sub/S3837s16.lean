import Mathlib
import Audit.A3837
import Audit.A3837s16

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3837s16

theorem solution : Audit.A3837.claim_16 ↔ Audit.A3837s16.claim_1 := by
  try unfold Audit.A3837.claim_16 Audit.A3837s16.claim_1
  rfl

end Sub.S3837s16
