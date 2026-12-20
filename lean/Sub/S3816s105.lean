import Mathlib
import Audit.A3816
import Audit.A3816s105

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3816s105

open scoped BigOperators

theorem solution : Audit.A3816.claim_105 ↔ Audit.A3816s105.claim_1 := by
  unfold Audit.A3816.claim_105 Audit.A3816s105.claim_1
  unfold Audit.A3816.hlPrintedCubicScaleRule
  simp only [Audit.A3816.hlPrintedEigenvectorPower, Audit.A3816.hlEigenvector,
    Audit.A3816s105.eigen, pow_one]

end Sub.S3816s105
