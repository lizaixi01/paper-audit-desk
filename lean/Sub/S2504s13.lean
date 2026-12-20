import Mathlib
import Audit.A2504
import Audit.A2504s13

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2504s13

open scoped BigOperators

theorem solution : Audit.A2504.claim_13 ↔ Audit.A2504s13.claim_1 := by
  unfold Audit.A2504.claim_13 Audit.A2504s13.claim_1
  unfold Audit.A2504.dcSpan1 Audit.A2504.dcMk Audit.A2504.cycMk Audit.A2504s13.generated Audit.A2504s13.word Audit.A2504s13.residue
  rfl

end Sub.S2504s13
