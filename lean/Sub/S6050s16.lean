import Mathlib
import Audit.A6050
import Audit.A6050s16

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6050s16

theorem solution : Audit.A6050.claim_16 ↔ Audit.A6050s16.claim_1 := by
  unfold Audit.A6050.claim_16 Audit.A6050.helfWords Audit.A6050s16.claim_1
  constructor
  · intro h n c ε hn hc he
    exact h n hn c ε hc he
  · intro h n hn c ε hc he
    exact h n c ε hn hc he

end Sub.S6050s16
