import Mathlib
import Audit.A3514
import Audit.A3514s13

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3514s13

open scoped BigOperators

theorem solution : Audit.A3514.claim_13 ↔ Audit.A3514s13.claim_1 := by
  unfold Audit.A3514.claim_13 Audit.A3514s13.claim_1
  constructor
  · intro h p e hp hp1
    simpa only [one_mul] using (h p 1 e hp hp1).symm
  · intro h p c X hp hp1
    exact (h p (c*X) hp hp1).symm

end Sub.S3514s13
