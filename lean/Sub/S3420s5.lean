import Mathlib
import Audit.A3420
import Audit.A3420s5

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3420s5

open scoped BigOperators

theorem solution : Audit.A3420.claim_5 ↔ Audit.A3420s5.claim_1 := by
  unfold Audit.A3420.claim_5 Audit.A3420s5.claim_1
  simp only [Audit.A3420.multiSqSum, Audit.A3420s5.multiSq, Finset.sum_filter]

end Sub.S3420s5
