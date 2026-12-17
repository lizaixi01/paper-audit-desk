import Mathlib
import Audit.A4299
import Audit.A4299s15

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4299s15

set_option maxHeartbeats 30000 in
theorem solution : Audit.A4299.claim_15 ↔ Audit.A4299s15.claim_1 := by
  first
  | rfl
  | exact Iff.rfl
  | (dsimp only [Audit.A4299.claim_15, Audit.A4299s15.claim_1]; rfl)
  | (simp only [Audit.A4299.claim_15, Audit.A4299s15.claim_1]; first | rfl | tauto)
  | (simp [Audit.A4299.claim_15, Audit.A4299s15.claim_1]; first | rfl | tauto | omega | linarith | norm_num | ring)

end Sub.S4299s15
