import Mathlib
import Audit.A3500
import Audit.A3500s10

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3500s10

open scoped BigOperators

theorem solution : Audit.A3500.claim_10 ↔ Audit.A3500s10.claim_1 := by
  unfold Audit.A3500.claim_10 Audit.A3500s10.claim_1
  unfold Monotone
  rfl

end Sub.S3500s10
