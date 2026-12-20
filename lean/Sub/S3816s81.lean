import Mathlib
import Audit.A3816
import Audit.A3816s81

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3816s81

open scoped BigOperators

theorem solution : Audit.A3816.claim_81 ↔ Audit.A3816s81.claim_1 := by
  unfold Audit.A3816.claim_81 Audit.A3816s81.claim_1
  constructor
  · intro h n A B hab L
    exact h n A B hab L
  · intro h n A B hab L
    exact h n A B hab.eq L

end Sub.S3816s81
