import Mathlib
import Audit.A2221
import Audit.A2221s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2221s1

set_option maxHeartbeats 30000 in
theorem solution : Audit.A2221.claim_1 ↔ Audit.A2221s1.claim_1 := by
  first
  | rfl
  | exact Iff.rfl
  | (dsimp only [Audit.A2221.claim_1, Audit.A2221s1.claim_1]; rfl)
  | (simp only [Audit.A2221.claim_1, Audit.A2221s1.claim_1]; first | rfl | tauto)
  | (dsimp only [Audit.A2221.claim_1, Audit.A2221s1.claim_1, Audit.A2221.gOne, Audit.A2221.degree, Audit.A2221.classes, Audit.A2221s1.G1, Audit.A2221s1.degG, Audit.A2221s1.mu22]; rfl)
  | (simp only [Audit.A2221.claim_1, Audit.A2221s1.claim_1, Audit.A2221.gOne, Audit.A2221.degree, Audit.A2221.classes, Audit.A2221s1.G1, Audit.A2221s1.degG, Audit.A2221s1.mu22]; first | rfl | tauto)
  | (simp [Audit.A2221.claim_1, Audit.A2221s1.claim_1, Audit.A2221.gOne, Audit.A2221.degree, Audit.A2221.classes, Audit.A2221s1.G1, Audit.A2221s1.degG, Audit.A2221s1.mu22]; first | rfl | tauto | omega | linarith | norm_num | ring)

end Sub.S2221s1
