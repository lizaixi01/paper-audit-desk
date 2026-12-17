import Mathlib
import Audit.A5820
import Audit.A5820s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5820s4

theorem solution : Audit.A5820.claim_4 ↔ Audit.A5820s4.claim_1 := by
  try unfold Audit.A5820.claim_4 Audit.A5820s4.claim_1
  push_cast; ring

end Sub.S5820s4
