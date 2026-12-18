import Audit.A2587
import Audit.A2587s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2587s1

set_option maxHeartbeats 100000 in
theorem solution : Audit.A2587.claim_1 ↔ Audit.A2587s1.claim_1 := by
  unfold Audit.A2587.claim_1 Audit.A2587s1.claim_1
  constructor
  · intro h T F
    exact (h T F).symm
  · intro h T F
    exact (h T F).symm

end Sub.S2587s1
