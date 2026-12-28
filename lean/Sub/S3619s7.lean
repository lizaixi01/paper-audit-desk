import Mathlib
import Audit.A3619
import Audit.A3619s7

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3619s7

set_option maxHeartbeats 30000 in
theorem solution : Audit.A3619.claim_7 ↔ Audit.A3619s7.claim_1 := by
  first
  | rfl
  | exact Iff.rfl
  | (dsimp only [Audit.A3619.claim_7, Audit.A3619s7.claim_1]; rfl)
  | (simp only [Audit.A3619.claim_7, Audit.A3619s7.claim_1]; first | rfl | tauto)
  | (simp [Audit.A3619.claim_7, Audit.A3619s7.claim_1]; first | rfl | tauto | omega | linarith | norm_num | ring)

end Sub.S3619s7
