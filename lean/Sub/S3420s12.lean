import Mathlib
import Audit.A3420
import Audit.A3420s12

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3420s12

open scoped BigOperators

theorem solution : Audit.A3420.claim_12 ↔ Audit.A3420s12.claim_1 := by
  unfold Audit.A3420.claim_12 Audit.A3420s12.claim_1
  simp only [one_div]

end Sub.S3420s12
