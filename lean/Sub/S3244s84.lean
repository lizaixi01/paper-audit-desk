import Mathlib
import Audit.A3244
import Audit.A3244s84

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3244s84

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3244.claim_84 ↔ Audit.A3244s84.claim_1 := by
  unfold Audit.A3244.claim_84 Audit.A3244s84.claim_1 Audit.A3244.stepsL Audit.A3244.complexMeanL Audit.A3244.omegaL Audit.A3244.D3L Audit.A3244s84.rootOfUnity
  constructor
  · intro h n
    exact h n
  · intro h n
    exact h n

end Sub.S3244s84
