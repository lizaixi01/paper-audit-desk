import Mathlib
import Audit.A3348
import Audit.A3348s20

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3348s20

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3348.claim_20 ↔ Audit.A3348s20.claim_1 := by
  constructor
  · intro h p F _ _ _ _ q k hk hhalf
    exact h F p k hk hhalf
  · intro h F _ _ _ p _ k hk hhalf
    exact h p F k hk hhalf

end Sub.S3348s20
