import Mathlib
import Audit.A3619
import Audit.A3619s6

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3619s6

theorem solution : Audit.A3619.claim_6 ↔ Audit.A3619s6.claim_1 := by
  constructor
  · intro h n Y u z hne hc hv lim hz dec
    exact h n Y u z hne hc hv hz lim dec
  · intro h n Y u z hne hc hv hz lim dec
    exact h n Y u z hne hc hv lim hz dec

end Sub.S3619s6
