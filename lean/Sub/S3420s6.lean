import Mathlib
import Audit.A3420
import Audit.A3420s6

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3420s6

open scoped BigOperators

theorem solution : Audit.A3420.claim_6 ↔ Audit.A3420s6.claim_1 := by
  unfold Audit.A3420.claim_6 Audit.A3420s6.claim_1
  simp only [div_eq_mul_inv, one_mul, mul_comm]

end Sub.S3420s6
