import Mathlib
import Audit.A3235
import Audit.A3235s35

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3235s35

open scoped BigOperators

theorem solution : Audit.A3235.claim_35 ↔ Audit.A3235s35.claim_1 := by
  unfold Audit.A3235.claim_35 Audit.A3235s35.claim_1
  unfold Audit.A3235.positiveGrid Audit.A3235.fR Audit.A3235.productR Audit.A3235.rowMass Audit.A3235.colMass Audit.A3235.printedRows Audit.A3235.multiRows Audit.A3235.multiR Audit.A3235.scaledR Audit.A3235.transR Audit.A3235s35.gammaRatio Audit.A3235s35.rows Audit.A3235s35.cols Audit.A3235s35.multinomial
  rfl

end Sub.S3235s35
