import Mathlib
import Audit.A3514
import Audit.A3514s10

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3514s10

open scoped BigOperators

theorem solution : Audit.A3514.claim_10 ↔ Audit.A3514s10.claim_1 := by
  unfold Audit.A3514.claim_10 Audit.A3514s10.claim_1
  exact Iff.rfl

end Sub.S3514s10
