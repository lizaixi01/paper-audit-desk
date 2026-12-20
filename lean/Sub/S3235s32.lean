import Mathlib
import Audit.A3235
import Audit.A3235s32

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3235s32

open scoped BigOperators

theorem solution : Audit.A3235.claim_32 ↔ Audit.A3235s32.claim_1 := by
  unfold Audit.A3235.claim_32 Audit.A3235s32.claim_1
  unfold Audit.A3235.positiveGrid Audit.A3235.okWeight Audit.A3235.betaCross Audit.A3235.betaRows Audit.A3235.mbetaR Audit.A3235.scaledR Audit.A3235.transR Audit.A3235.meanR Audit.A3235.gMean Audit.A3235.weightedPowers Audit.A3235.printedDen Audit.A3235.degreeR Audit.A3235.betaConst Audit.A3235.factorsR Audit.A3235.factorR Audit.A3235.inverseFactors Audit.A3235s32.rb Audit.A3235s32.cb Audit.A3235s32.mbeta Audit.A3235s32.rows Audit.A3235s32.cols
  rfl

end Sub.S3235s32
