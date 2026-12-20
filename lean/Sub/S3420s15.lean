import Mathlib
import Audit.A3420
import Audit.A3420s15

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3420s15

open scoped BigOperators

theorem solution : Audit.A3420.claim_15 ↔ Audit.A3420s15.claim_1 := by
  unfold Audit.A3420.claim_15 Audit.A3420s15.claim_1
  simp only [Nat.cast_pow]

end Sub.S3420s15
