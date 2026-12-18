import Mathlib
import Audit.A3832
import Audit.A3832s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3832s2

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3832.claim_2 ↔ Audit.A3832s2.claim_1 := by
  unfold Audit.A3832.claim_2 Audit.A3832s2.claim_1 Audit.A3832.f_conv Audit.A3832.G_u
  constructor
  · intro h N T n k τ hT hTN hn hk hkn hτ hτ2
    exact h N T n k τ hT hTN hn hk hkn hτ hτ2
  · intro h N T n k τ hT hTN hn hk hkn hτ hτ2
    exact h N T n k τ hT hTN hn hk hkn hτ hτ2

end Sub.S3832s2
