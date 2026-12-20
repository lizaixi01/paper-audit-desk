import Mathlib
import Audit.A3816
import Audit.A3816s89

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3816s89

open scoped BigOperators

theorem solution : Audit.A3816.claim_89 ↔ Audit.A3816s89.claim_1 := by
  unfold Audit.A3816.claim_89 Audit.A3816s89.claim_1
  unfold Audit.A3816.hlPrintedFrobInnerIdentities
  simp only [Audit.A3816.hlRectTensorSq, Audit.A3816.hlFrobInnerRect, Audit.A3816.hlTri,
    Audit.A3816s89.normSquare, Audit.A3816s89.inner, sq_abs]

end Sub.S3816s89
