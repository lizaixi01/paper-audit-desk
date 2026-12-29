import Mathlib
import Audit.A10684
import Audit.A10684s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10684s3

set_option maxHeartbeats 30000 in
theorem solution : Audit.A10684.claim_3 ↔ Audit.A10684s3.claim_1 := by
  first
  | rfl
  | exact Iff.rfl
  | (dsimp only [Audit.A10684.claim_3, Audit.A10684s3.claim_1]; rfl)
  | (simp only [Audit.A10684.claim_3, Audit.A10684s3.claim_1]; first | rfl | tauto)
  | (dsimp only [Audit.A10684.claim_3, Audit.A10684s3.claim_1, Audit.A10684.f57]; rfl)
  | (simp only [Audit.A10684.claim_3, Audit.A10684s3.claim_1, Audit.A10684.f57]; first | rfl | tauto)
  | (simp [Audit.A10684.claim_3, Audit.A10684s3.claim_1, Audit.A10684.f57]; first | rfl | tauto | omega | linarith | norm_num | ring)

end Sub.S10684s3
