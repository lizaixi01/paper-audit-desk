import Mathlib
import Audit.A4499
import Audit.A4499s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4668

theorem solution : Audit.A4499.claim_2 ↔ Audit.A4499s2.claim_1 := by
  unfold Audit.A4499.claim_2 Audit.A4499s2.claim_1
  rfl

end Sub.S4668
