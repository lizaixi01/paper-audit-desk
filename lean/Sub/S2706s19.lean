import Mathlib
import Audit.A2706
import Audit.A2706s19

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2706s19

set_option maxHeartbeats 30000 in
theorem solution : Audit.A2706.claim_19 ↔ Audit.A2706s19.claim_1 := by
  first
  | rfl
  | exact Iff.rfl
  | (dsimp only [Audit.A2706.claim_19, Audit.A2706s19.claim_1]; rfl)
  | (simp only [Audit.A2706.claim_19, Audit.A2706s19.claim_1]; first | rfl | tauto)
  | (dsimp only [Audit.A2706.claim_19, Audit.A2706s19.claim_1, Audit.A2706.gaussBinom, Audit.A2706s19.gaussian13Rows, Audit.A2706s19.gaussian13Columns, Audit.A2706s19.steinerBlockCount, Audit.A2706s19.gaussian32]; rfl)
  | (simp only [Audit.A2706.claim_19, Audit.A2706s19.claim_1, Audit.A2706.gaussBinom, Audit.A2706s19.gaussian13Rows, Audit.A2706s19.gaussian13Columns, Audit.A2706s19.steinerBlockCount, Audit.A2706s19.gaussian32]; first | rfl | tauto)
  | (simp [Audit.A2706.claim_19, Audit.A2706s19.claim_1, Audit.A2706.gaussBinom, Audit.A2706s19.gaussian13Rows, Audit.A2706s19.gaussian13Columns, Audit.A2706s19.steinerBlockCount, Audit.A2706s19.gaussian32]; first | rfl | tauto | omega | linarith | norm_num | ring)

end Sub.S2706s19
