import Mathlib
import Audit.A2739
import Audit.A2739s14

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2739s14

set_option maxHeartbeats 120000 in
theorem solution : Audit.A2739.claim_14 ↔ Audit.A2739s14.claim_1 := by
  first
  | rfl
  | exact Iff.rfl
  | (dsimp only [Audit.A2739.claim_14, Audit.A2739s14.claim_1]; rfl)
  | (simp only [Audit.A2739.claim_14, Audit.A2739s14.claim_1]; first | rfl | tauto)
  | (dsimp only [Audit.A2739.claim_14, Audit.A2739s14.claim_1, Audit.A2739.auditCond, Audit.A2739.auditNormSq, Audit.A2739.auditCross, Audit.A2739.auditNumericBounds]; rfl)
  | (simp only [Audit.A2739.claim_14, Audit.A2739s14.claim_1, Audit.A2739.auditCond, Audit.A2739.auditNormSq, Audit.A2739.auditCross, Audit.A2739.auditNumericBounds]; first | rfl | tauto)
  | (simp [Audit.A2739.claim_14, Audit.A2739s14.claim_1, Audit.A2739.auditCond, Audit.A2739.auditNormSq, Audit.A2739.auditCross, Audit.A2739.auditNumericBounds]; first | rfl | tauto | omega | linarith | norm_num | ring)

end Sub.S2739s14
