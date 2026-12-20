import Mathlib
import Audit.A3561
import Audit.A3561s10

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3561s10

open scoped BigOperators

theorem solution : Audit.A3561.claim_10 ↔ Audit.A3561s10.claim_1 := by
  unfold Audit.A3561.claim_10 Audit.A3561s10.claim_1
  unfold Audit.A3561.IsSquareFreeMonomialIdeal Audit.A3561.monomialIdeal Audit.A3561s10.squarefree Audit.A3561s10.extendL Audit.A3561s10.extendR
  rfl

end Sub.S3561s10
