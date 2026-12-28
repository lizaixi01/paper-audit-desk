import Mathlib
import Audit.A10236
import Audit.A10236s26

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10236s26

theorem solution : Audit.A10236.claim_26 ↔ Audit.A10236s26.claim_1 := by
  try unfold Audit.A10236.claim_26 Audit.A10236s26.claim_1
  grind

end Sub.S10236s26
