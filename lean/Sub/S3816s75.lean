import Mathlib
import Audit.A3816
import Audit.A3816s75

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3816s75

open scoped BigOperators

theorem solution : Audit.A3816.claim_75 ↔ Audit.A3816s75.claim_1 := by
  unfold Audit.A3816.claim_75 Audit.A3816s75.claim_1
  unfold Audit.A3816.hlPrintedMatrixMonomialNumber
  simp only [Audit.A3816.hlMatrixPermutationPolynomialView, Audit.A3816s75.permutationPolynomial]

end Sub.S3816s75
