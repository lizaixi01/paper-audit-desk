import Mathlib
import Audit.A4030
import Audit.A4030s36

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4030s36

set_option maxHeartbeats 100000 in
theorem solution : Audit.A4030.claim_36 ↔ Audit.A4030s36.claim_1 := by
  constructor
  · intro h n k
    exact h n k
  · intro h n k
    exact h n k

end Sub.S4030s36
