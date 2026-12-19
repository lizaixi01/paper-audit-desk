import Mathlib
import Audit.A6753
import Audit.A6753s10

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6753s10

set_option maxHeartbeats 100000 in
theorem solution : Audit.A6753.claim_10 ↔ Audit.A6753s10.claim_1 := by
  exact Iff.rfl

end Sub.S6753s10
