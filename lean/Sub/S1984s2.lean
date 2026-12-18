import Mathlib
import Audit.A1984
import Audit.A1984s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S1984s2

set_option maxHeartbeats 100000 in
theorem solution : Audit.A1984.claim_2 ↔ Audit.A1984s2.claim_1 := by
  unfold Audit.A1984.claim_2 Audit.A1984s2.claim_1 Audit.A1984.printedEdgeTotal
  constructor
  · intro h n hn
    exact h n hn
  · intro h n hn
    exact h n hn

end Sub.S1984s2
