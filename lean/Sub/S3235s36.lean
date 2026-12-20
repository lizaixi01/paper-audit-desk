import Mathlib
import Audit.A3235
import Audit.A3235s36

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3235s36

open scoped BigOperators

theorem solution : Audit.A3235.claim_36 ↔ Audit.A3235s36.claim_1 := by
  unfold Audit.A3235.claim_36 Audit.A3235s36.claim_1
  unfold Audit.A3235.positiveGrid Audit.A3235.fR Audit.A3235.productR Audit.A3235.rowMass Audit.A3235.colMass Audit.A3235.degreeR Audit.A3235.factorsR Audit.A3235.factorR Audit.A3235.betaRows Audit.A3235.mbetaR Audit.A3235.scaledR Audit.A3235.transR Audit.A3235s36.gammaRatio Audit.A3235s36.rows Audit.A3235s36.cols Audit.A3235s36.rb Audit.A3235s36.cb Audit.A3235s36.mbeta
  rfl

end Sub.S3235s36
