import Mathlib
import Audit.A3269
import Audit.A3269s58

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3269s58

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3269.claim_58 ↔ Audit.A3269s58.claim_1 := by
  constructor
  · intro h p F _ _ _ q k c hc hcard hk hhalf
    exact h F p c k hc hcard hk hhalf
  · intro h F _ _ p _ c k hc hcard hk hhalf
    exact h p F k c hc hcard hk hhalf

end Sub.S3269s58
