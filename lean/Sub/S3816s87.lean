import Mathlib
import Audit.A3816
import Audit.A3816s87

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3816s87

open scoped BigOperators

theorem solution : Audit.A3816.claim_87 ↔ Audit.A3816s87.claim_1 := by
  unfold Audit.A3816.claim_87 Audit.A3816s87.claim_1
  exact Iff.rfl

end Sub.S3816s87
