import Mathlib
import Audit.A4236
import Audit.A4236s14

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4236s14

set_option maxHeartbeats 30000 in
theorem solution : Audit.A4236.claim_14 ↔ Audit.A4236s14.claim_1 := by
  first
  | rfl
  | exact Iff.rfl
  | (dsimp only [Audit.A4236.claim_14, Audit.A4236s14.claim_1]; rfl)
  | (simp only [Audit.A4236.claim_14, Audit.A4236s14.claim_1]; first | rfl | tauto)
  | (dsimp only [Audit.A4236.claim_14, Audit.A4236s14.claim_1, Audit.A4236.poly, Audit.A4236.discPrint]; rfl)
  | (simp only [Audit.A4236.claim_14, Audit.A4236s14.claim_1, Audit.A4236.poly, Audit.A4236.discPrint]; first | rfl | tauto)
  | (simp [Audit.A4236.claim_14, Audit.A4236s14.claim_1, Audit.A4236.poly, Audit.A4236.discPrint]; first | rfl | tauto | omega | linarith | norm_num | ring)

end Sub.S4236s14
