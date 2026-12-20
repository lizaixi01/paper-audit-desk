import Mathlib
import Audit.A3049
import Audit.A3049s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3049s1

open scoped BigOperators

theorem solution : Audit.A3049.claim_1 ↔ Audit.A3049s1.claim_1 := by
  unfold Audit.A3049.claim_1 Audit.A3049s1.claim_1
  unfold Audit.A3049.IsSymmetrizableGCM Audit.A3049.cartanRank Audit.A3049.extendedCartanMatrix Audit.A3049s1.symmetrizable Audit.A3049s1.rankA Audit.A3049s1.extended
  rfl

end Sub.S3049s1
