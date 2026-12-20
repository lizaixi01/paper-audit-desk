import Mathlib
import Audit.A3514
import Audit.A3514s16

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3514s16

open scoped BigOperators

theorem solution : Audit.A3514.claim_16 ↔ Audit.A3514s16.claim_1 := by
  unfold Audit.A3514.claim_16 Audit.A3514s16.claim_1
  constructor
  · intro h u ε K hu hε hε1 hK
    simpa only [mul_one] using h ε K u 1 1 hε hε1 hK (by simpa only [mul_one] using hu)
  · intro h ε K n p t hε hε1 hK hu
    simpa only [mul_assoc] using h (n*p*t) ε K hu hε hε1 hK

end Sub.S3514s16
