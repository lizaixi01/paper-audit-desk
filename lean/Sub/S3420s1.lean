import Mathlib
import Audit.A3420
import Audit.A3420s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3420s1

open scoped BigOperators

theorem solution : Audit.A3420.claim_1 ↔ Audit.A3420s1.claim_1 := by
  unfold Audit.A3420.claim_1 Audit.A3420s1.claim_1
  simp only [Audit.A3420s1.sumThree, Finset.sum_filter, Finset.sum_product]

end Sub.S3420s1
