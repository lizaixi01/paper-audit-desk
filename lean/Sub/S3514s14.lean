import Mathlib
import Audit.A3514
import Audit.A3514s14

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3514s14

open scoped BigOperators

theorem solution : Audit.A3514.claim_14 ↔ Audit.A3514s14.claim_1 := by
  unfold Audit.A3514.claim_14 Audit.A3514s14.claim_1
  constructor
  · intro h p β hp hp1 hβ
    exact h β p hβ hp hp1
  · intro h β p hβ hp hp1
    exact h p β hp hp1 hβ

end Sub.S3514s14
