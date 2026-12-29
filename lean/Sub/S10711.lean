import Audit.A10684
import Audit.A10684s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10711

theorem solution : Audit.A10684.claim_4 ↔ Audit.A10684s4.claim_1 := by
  constructor
  · intro h A B ha hab x y hx ex hy ey
    exact h A B x y ha hab hx hy ex ey
  · intro h A B x y ha hab hx hy ex ey
    exact h A B ha hab x y hx ex hy ey

end Sub.S10711
