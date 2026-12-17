import Mathlib
import Audit.A4030
import Audit.A4030s62

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4030s62

set_option maxHeartbeats 30000 in
theorem solution : Audit.A4030.claim_62 ↔ Audit.A4030s62.claim_1 := by
  first
  | rfl
  | exact Iff.rfl
  | (dsimp only [Audit.A4030.claim_62, Audit.A4030s62.claim_1]; rfl)
  | (simp only [Audit.A4030.claim_62, Audit.A4030s62.claim_1]; first | rfl | tauto)
  | (dsimp only [Audit.A4030.claim_62, Audit.A4030s62.claim_1, Audit.A4030.rTermS, Audit.A4030.iterRS, Audit.A4030.rcS, Audit.A4030s62.R1, Audit.A4030s62.Rc]; rfl)
  | (simp only [Audit.A4030.claim_62, Audit.A4030s62.claim_1, Audit.A4030.rTermS, Audit.A4030.iterRS, Audit.A4030.rcS, Audit.A4030s62.R1, Audit.A4030s62.Rc]; first | rfl | tauto)
  | (simp [Audit.A4030.claim_62, Audit.A4030s62.claim_1, Audit.A4030.rTermS, Audit.A4030.iterRS, Audit.A4030.rcS, Audit.A4030s62.R1, Audit.A4030s62.Rc]; first | rfl | tauto | omega | linarith | norm_num | ring)

end Sub.S4030s62
