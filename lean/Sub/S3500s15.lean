import Mathlib
import Audit.A3500
import Audit.A3500s15

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3500s15

theorem solution : Audit.A3500.claim_15 ↔ Audit.A3500s15.claim_1 := by
  unfold Audit.A3500.claim_15 Audit.A3500s15.claim_1
  simp only [Audit.A3500s15.rows, List.foldr_cons, List.foldr_nil, Audit.A3500s15.rowBound,
    zero_mul, add_zero, zero_add, and_true]

end Sub.S3500s15
