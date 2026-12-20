import Mathlib
import Audit.A3526
import Audit.A3526s19

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3526s19

open scoped BigOperators

theorem solution : Audit.A3526.claim_19 ↔ Audit.A3526s19.claim_1 := by
  unfold Audit.A3526.claim_19 Audit.A3526s19.claim_1
  unfold Audit.A3526.diracFracMax Audit.A3526.diracFracMaxR Audit.A3526.minDeg Audit.A3526.kSubsets Audit.A3526.fracMatchNum Audit.A3526.isFracMatching Audit.A3526s19.threshold Audit.A3526s19.minDegree Audit.A3526s19.subsets Audit.A3526s19.fractionalValue Audit.A3526s19.fractional
  rfl

end Sub.S3526s19
