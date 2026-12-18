import Audit.A3807
import Audit.A3807s7

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3807s7

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3807.claim_7 ↔ Audit.A3807s7.claim_1 := by
  unfold Audit.A3807.claim_7 Audit.A3807s7.claim_1
  constructor
  · intro h n k d C hc hl a ha
    exact h n k d C hc hl (Audit.A3807.gcBinaryWeight a) a rfl ha
  · intro h n k d C hc hl m a hm ha
    subst m
    exact h n k d C hc hl a ha

end Sub.S3807s7
