import Mathlib
import Audit.A4368
import Audit.A4368s7

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4368s7

theorem solution : Audit.A4368.claim_7 ↔ Audit.A4368s7.claim_1 := by
  try unfold Audit.A4368.claim_7 Audit.A4368s7.claim_1
  grind

end Sub.S4368s7
