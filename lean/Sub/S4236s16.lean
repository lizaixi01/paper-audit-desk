import Mathlib
import Audit.A4236
import Audit.A4236s16

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4236s16

set_option maxHeartbeats 30000 in
theorem solution : Audit.A4236.claim_16 ↔ Audit.A4236s16.claim_1 := by
  first
  | rfl
  | exact Iff.rfl
  | (dsimp only [Audit.A4236.claim_16, Audit.A4236s16.claim_1]; rfl)
  | (simp only [Audit.A4236.claim_16, Audit.A4236s16.claim_1]; first | rfl | tauto)
  | (dsimp only [Audit.A4236.claim_16, Audit.A4236s16.claim_1, Audit.A4236.poly, Audit.A4236.discPrint, Audit.A4236.xOne]; rfl)
  | (simp only [Audit.A4236.claim_16, Audit.A4236s16.claim_1, Audit.A4236.poly, Audit.A4236.discPrint, Audit.A4236.xOne]; first | rfl | tauto)
  | (simp [Audit.A4236.claim_16, Audit.A4236s16.claim_1, Audit.A4236.poly, Audit.A4236.discPrint, Audit.A4236.xOne]; first | rfl | tauto | omega | linarith | norm_num | ring)

end Sub.S4236s16
