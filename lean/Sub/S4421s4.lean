import Mathlib
import Audit.A4421
import Audit.A4421s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4421s4

theorem solution : Audit.A4421.claim_4 ↔ Audit.A4421s4.claim_1 := by
  try unfold Audit.A4421.claim_4 Audit.A4421s4.claim_1
  rfl

end Sub.S4421s4
