import Mathlib
import Audit.A2389
import Audit.A2389s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2389s2

set_option maxHeartbeats 100000 in
theorem solution : Audit.A2389.claim_2 ↔ Audit.A2389s2.claim_1 := by
  unfold Audit.A2389.claim_2 Audit.A2389s2.claim_1 Audit.A2389.derivativeNumerator
  constructor
  · intro h t θ ht h0 h1
    exact h t θ ht h0 h1
  · intro h t θ ht h0 h1
    exact h t θ ht h0 h1

end Sub.S2389s2
