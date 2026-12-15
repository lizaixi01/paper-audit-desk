import Mathlib
import Audit.A3538
import Audit.A3538s7

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3538s7

set_option maxHeartbeats 30000 in
theorem solution : Audit.A3538.claim_7 ↔ Audit.A3538s7.claim_1 := by
  first
  | rfl
  | exact Iff.rfl
  | (dsimp only [Audit.A3538.claim_7, Audit.A3538s7.claim_1]; rfl)
  | (simp only [Audit.A3538.claim_7, Audit.A3538s7.claim_1]; first | rfl | tauto)
  | (dsimp only [Audit.A3538.claim_7, Audit.A3538s7.claim_1, Audit.A3538.vFun, Audit.A3538.digitAt, Audit.A3538s7.paperV]; rfl)
  | (simp only [Audit.A3538.claim_7, Audit.A3538s7.claim_1, Audit.A3538.vFun, Audit.A3538.digitAt, Audit.A3538s7.paperV]; first | rfl | tauto)
  | (simp [Audit.A3538.claim_7, Audit.A3538s7.claim_1, Audit.A3538.vFun, Audit.A3538.digitAt, Audit.A3538s7.paperV]; first | rfl | tauto | omega | linarith | norm_num | ring)

end Sub.S3538s7
