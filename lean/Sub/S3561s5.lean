import Mathlib
import Audit.A3561
import Audit.A3561s5

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3561s5

open scoped BigOperators

theorem solution : Audit.A3561.claim_5 ↔ Audit.A3561s5.claim_1 := by
  unfold Audit.A3561.claim_5 Audit.A3561s5.claim_1
  unfold Audit.A3561.IsMonomialIdeal Audit.A3561.monomialIdeal Audit.A3561s5.monomialIdeal
  rfl

end Sub.S3561s5
