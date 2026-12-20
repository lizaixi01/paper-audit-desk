import Mathlib
import Audit.A2350
import Audit.A2350s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2350s2

open scoped BigOperators

theorem solution : Audit.A2350.claim_2 ↔ Audit.A2350s2.claim_1 := by
  unfold Audit.A2350.claim_2 Audit.A2350s2.claim_1
  rfl

end Sub.S2350s2
