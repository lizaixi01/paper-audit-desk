import Mathlib
import Audit.A3514
import Audit.A3514s25

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3514s25

open scoped BigOperators

theorem solution : Audit.A3514.claim_25 ↔ Audit.A3514s25.claim_1 := by
  unfold Audit.A3514.claim_25 Audit.A3514s25.claim_1
  constructor
  · intro h δ ρ hd hd1 hr hr1
    exact h ρ δ hd hd1 hr hr1
  · intro h ρ δ hd hd1 hr hr1
    exact h δ ρ hd hd1 hr hr1

end Sub.S3514s25
