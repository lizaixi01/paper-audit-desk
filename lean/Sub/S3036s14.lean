import Mathlib
import Audit.A3036
import Audit.A3036s14

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3036s14

set_option maxHeartbeats 30000 in
theorem solution : Audit.A3036.claim_14 ↔ Audit.A3036s14.claim_1 := by
  first
  | rfl
  | exact Iff.rfl
  | (dsimp only [Audit.A3036.claim_14, Audit.A3036s14.claim_1]; rfl)
  | (simp only [Audit.A3036.claim_14, Audit.A3036s14.claim_1]; first | rfl | tauto)
  | (dsimp only [Audit.A3036.claim_14, Audit.A3036s14.claim_1, Audit.A3036.oneStepAdj, Audit.A3036.oneStep, Audit.A3036.triSeq, Audit.A3036.triType, Audit.A3036.triGraph, Audit.A3036s14.TriangAdj]; rfl)
  | (simp only [Audit.A3036.claim_14, Audit.A3036s14.claim_1, Audit.A3036.oneStepAdj, Audit.A3036.oneStep, Audit.A3036.triSeq, Audit.A3036.triType, Audit.A3036.triGraph, Audit.A3036s14.TriangAdj]; first | rfl | tauto)
  | (simp [Audit.A3036.claim_14, Audit.A3036s14.claim_1, Audit.A3036.oneStepAdj, Audit.A3036.oneStep, Audit.A3036.triSeq, Audit.A3036.triType, Audit.A3036.triGraph, Audit.A3036s14.TriangAdj]; first | rfl | tauto | omega | linarith | norm_num | ring)

end Sub.S3036s14
