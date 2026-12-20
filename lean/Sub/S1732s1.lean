import Mathlib
import Audit.A1732
import Audit.A1732s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S1732s1

open scoped BigOperators

theorem solution : Audit.A1732.claim_1 ↔ Audit.A1732s1.claim_1 := by
  unfold Audit.A1732.claim_1 Audit.A1732s1.claim_1
  unfold Audit.A1732.alphaTop Audit.A1732.alphaEigenvalue Audit.A1732s1.maxEigen IsGreatest Audit.A1732s1.isEigen
  rfl

end Sub.S1732s1
