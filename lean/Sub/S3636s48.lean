import Mathlib
import Audit.A3636
import Audit.A3636s48

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3636s48

open scoped BigOperators

theorem solution : Audit.A3636.claim_48 ↔ Audit.A3636s48.claim_1 := by
  unfold Audit.A3636.claim_48 Audit.A3636s48.claim_1
  exact Iff.rfl

end Sub.S3636s48
