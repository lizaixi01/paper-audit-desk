import Audit.A4259
import Audit.A4259s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7492

theorem solution : Audit.A4259.claim_4 ↔ Audit.A4259s4.claim_1 := by
  unfold Audit.A4259.claim_4 Audit.A4259s4.claim_1
  exact Iff.rfl

end Sub.S7492
