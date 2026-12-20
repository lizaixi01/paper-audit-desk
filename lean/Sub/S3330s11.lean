import Mathlib
import Audit.A3330
import Audit.A3330s11

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3330s11

open scoped BigOperators

theorem solution : Audit.A3330.claim_11 ↔ Audit.A3330s11.claim_1 := by
  unfold Audit.A3330.claim_11 Audit.A3330s11.claim_1
  exact Iff.rfl

end Sub.S3330s11
