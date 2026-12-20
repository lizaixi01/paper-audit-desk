import Mathlib
import Audit.A3816
import Audit.A3816s104

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3816s104

open scoped BigOperators

theorem solution : Audit.A3816.claim_104 ↔ Audit.A3816s104.claim_1 := by
  unfold Audit.A3816.claim_104 Audit.A3816s104.claim_1
  exact Iff.rfl

end Sub.S3816s104
