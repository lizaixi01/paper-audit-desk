import Mathlib
import Audit.A3267
import Audit.A3267s6

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3267s6

theorem solution : Audit.A3267.claim_6 ↔ Audit.A3267s6.claim_1 := by
  unfold Audit.A3267.claim_6 Audit.A3267s6.claim_1 Audit.A3267s6.chiSL7 Audit.A3267s6.massExpressionN7
  simp only [neg_div, eq_self_iff_true, true_and]

end Sub.S3267s6
