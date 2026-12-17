import Audit.A4030
import Audit.A4030s96

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6101

theorem solution : Audit.A4030.claim_96 ↔ Audit.A4030s96.claim_1 := by
  constructor
  · intro h K _ _ _ b
    exact h K b
  · intro h K _ _ _ b
    exact h K b

end Sub.S6101
