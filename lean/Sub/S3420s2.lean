import Mathlib
import Audit.A3420
import Audit.A3420s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3420s2

open scoped BigOperators

theorem solution : Audit.A3420.claim_2 ↔ Audit.A3420s2.claim_1 := by
  unfold Audit.A3420.claim_2 Audit.A3420s2.claim_1
  simp only [Finset.sum_filter, Finset.sum_product]

end Sub.S3420s2
