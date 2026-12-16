import Mathlib
import Audit.A4346
import Audit.A4346s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4443

theorem solution : Audit.A4346.claim_2 ↔ Audit.A4346s2.claim_1 := by
  constructor
  · intro h n hn F hUC
    exact h n hn F hUC
  · intro h n hn G hUC
    exact h n hn G hUC

end Sub.S4443
