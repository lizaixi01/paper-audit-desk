import Mathlib
import Audit.A3514
import Audit.A3514s12

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3514s12

open scoped BigOperators

theorem solution : Audit.A3514.claim_12 ↔ Audit.A3514s12.claim_1 := by
  unfold Audit.A3514.claim_12 Audit.A3514s12.claim_1
  constructor
  · intro h m p hp
    exact (h m p hp).symm
  · intro h m p hp
    exact (h m p hp).symm

end Sub.S3514s12
