import Mathlib
import Audit.A3420
import Audit.A3420s13

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3420s13

open scoped BigOperators

theorem solution : Audit.A3420.claim_13 ↔ Audit.A3420s13.claim_1 := by
  unfold Audit.A3420.claim_13 Audit.A3420s13.claim_1
  rfl

end Sub.S3420s13
