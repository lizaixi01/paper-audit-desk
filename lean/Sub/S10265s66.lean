import Mathlib
import Audit.A10265
import Audit.A10265s66

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10265s66

theorem solution : Audit.A10265.claim_66 ↔ Audit.A10265s66.claim_1 := by
  constructor
  · intro h
    constructor
    · intro c s x y hc hs hx hxy hy
      exact (h c s hc hs).1 x y hx hxy hy
    · intro c s hc hs
      exact (h c s hc hs).2
  · intro h c s hc hs
    exact ⟨fun x y hx hxy hy => h.1 c s x y hc hs hx hxy hy, h.2 c s hc hs⟩

end Sub.S10265s66
