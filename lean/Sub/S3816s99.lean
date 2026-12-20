import Mathlib
import Audit.A3816
import Audit.A3816s99

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3816s99

open scoped BigOperators

theorem solution : Audit.A3816.claim_99 ↔ Audit.A3816s99.claim_1 := by
  unfold Audit.A3816.claim_99 Audit.A3816s99.claim_1
  unfold Audit.A3816.hlPrintedMatrixBilateralKernel
  constructor
  · intro h n A
    exact (h n A).symm
  · intro h n A
    exact (h n A).symm

end Sub.S3816s99
