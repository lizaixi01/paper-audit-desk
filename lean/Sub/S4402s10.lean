import Mathlib
import Audit.A4402
import Audit.A4402s10

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4402s10

theorem solution : Audit.A4402.claim_10 ↔ Audit.A4402s10.claim_1 := by
  try unfold Audit.A4402.claim_10 Audit.A4402s10.claim_1
  grind

end Sub.S4402s10
