import Mathlib
import Audit.A3514
import Audit.A3514s26

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3514s26

open scoped BigOperators

theorem solution : Audit.A3514.claim_26 ↔ Audit.A3514s26.claim_1 := by
  unfold Audit.A3514.claim_26 Audit.A3514s26.claim_1
  exact Iff.rfl

end Sub.S3514s26
