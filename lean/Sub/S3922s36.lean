import Mathlib
import Audit.A3922
import Audit.A3922s36

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3922s36

set_option maxHeartbeats 30000 in
theorem solution : Audit.A3922.claim_36 ↔ Audit.A3922s36.claim_1 := by
  first
  | rfl
  | exact Iff.rfl
  | (dsimp only [Audit.A3922.claim_36, Audit.A3922s36.claim_1]; rfl)
  | (simp only [Audit.A3922.claim_36, Audit.A3922s36.claim_1]; first | rfl | tauto)
  | (simp [Audit.A3922.claim_36, Audit.A3922s36.claim_1]; first | rfl | tauto | omega | linarith | norm_num | ring)

end Sub.S3922s36
