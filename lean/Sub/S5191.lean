import Audit.A5111
import Audit.A5111s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5191

theorem solution : Audit.A5111.claim_1 ↔ Audit.A5111s1.claim_1 := by
  constructor
  · intro h E _ _ _ X T n
    exact h E X n T
  intro h E _ _ _ X n T
  exact h E X T n

end Sub.S5191
