import Mathlib
import Audit.A3561
import Audit.A3561s9

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3561s9

open scoped BigOperators

theorem solution : Audit.A3561.claim_9 ↔ Audit.A3561s9.claim_1 := by
  unfold Audit.A3561.claim_9 Audit.A3561s9.claim_1
  unfold Audit.A3561.graphEdgeIdeal Audit.A3561.edgeIdeal Audit.A3561.Clutter.ofGraph Audit.A3561.maxHomogIdeal Audit.A3561.varPrime Audit.A3561s9.edgeIdeal Audit.A3561s9.maximalIdeal
  rfl

end Sub.S3561s9
