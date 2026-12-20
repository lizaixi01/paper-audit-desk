import Mathlib
import Audit.A3806
import Audit.A3806s50

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3806s50

open scoped BigOperators

theorem solution : Audit.A3806.claim_50 ↔ Audit.A3806s50.claim_1 := by
  unfold Audit.A3806.claim_50 Audit.A3806s50.claim_1
  unfold Audit.A3806.isCode Audit.A3806.exactDist Audit.A3806.distAtLeast Audit.A3806.rk Audit.A3806.space Audit.A3806.nz Audit.A3806.enc Audit.A3806.info Audit.A3806.shortSet Audit.A3806.recover Audit.A3806s50.code Audit.A3806s50.exact Audit.A3806s50.dist Audit.A3806s50.rankOf Audit.A3806s50.wt Audit.A3806s50.encode Audit.A3806s50.info Audit.A3806s50.localAt
  rfl

end Sub.S3806s50
