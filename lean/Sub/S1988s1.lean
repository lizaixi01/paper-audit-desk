import Mathlib
import Audit.A1988
import Audit.A1988s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S1988s1

set_option maxHeartbeats 100000 in
theorem solution : Audit.A1988.claim_1 ↔ Audit.A1988s1.claim_1 := by
  unfold Audit.A1988.claim_1 Audit.A1988s1.claim_1 Audit.A1988.printedPathVertices Audit.A1988.printedGraphVertices
  constructor
  · intro h n hn
    exact h n hn
  · intro h n hn
    exact h n hn

end Sub.S1988s1
