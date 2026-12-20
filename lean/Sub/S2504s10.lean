import Mathlib
import Audit.A2504
import Audit.A2504s10

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2504s10

open scoped BigOperators

theorem solution : Audit.A2504.claim_10 ↔ Audit.A2504s10.claim_1 := by
  unfold Audit.A2504.claim_10 Audit.A2504s10.claim_1
  unfold Audit.A2504.dcSpan1 Audit.A2504.dcMk Audit.A2504.cycMk Audit.A2504.polyToVecCode Audit.A2504.tauMap Audit.A2504.vecToPoly Audit.A2504.leeWeightEnum Audit.A2504.dcLeeWt Audit.A2504.leeWeight Audit.A2504s10.generated Audit.A2504s10.word Audit.A2504s10.residue Audit.A2504s10.codewords Audit.A2504s10.toResidues Audit.A2504s10.asPoly Audit.A2504s10.weightEnum Audit.A2504s10.weight Audit.A2504s10.lee
  rfl

end Sub.S2504s10
