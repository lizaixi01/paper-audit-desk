import Mathlib
import Audit.A2823
import Audit.A2823s26

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2823s26

set_option maxHeartbeats 100000 in
theorem solution : Audit.A2823.claim_26 ↔ Audit.A2823s26.claim_1 := by
  unfold Audit.A2823.claim_26 Audit.A2823s26.claim_1 Audit.A2823.nMat Audit.A2823.hTrace
  constructor
  · intro h F f fi hc
    exact h F hc
  · intro h F f fi hc
    exact h F hc

end Sub.S2823s26
