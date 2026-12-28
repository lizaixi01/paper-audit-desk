import Mathlib
import Audit.A2710
import Audit.A2710s17

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2710s17

set_option maxHeartbeats 30000 in
theorem solution : Audit.A2710.claim_17 ↔ Audit.A2710s17.claim_1 := by
  first
  | rfl
  | exact Iff.rfl
  | (dsimp only [Audit.A2710.claim_17, Audit.A2710s17.claim_1]; rfl)
  | (simp only [Audit.A2710.claim_17, Audit.A2710s17.claim_1]; first | rfl | tauto)
  | (dsimp only [Audit.A2710.claim_17, Audit.A2710s17.claim_1, Audit.A2710.UPlan, Audit.A2710.Uok, Audit.A2710.Urows, Audit.A2710.Utot, Audit.A2710.UH, Audit.A2710s17.uotPlanSum, Audit.A2710s17.uotEntropy]; rfl)
  | (simp only [Audit.A2710.claim_17, Audit.A2710s17.claim_1, Audit.A2710.UPlan, Audit.A2710.Uok, Audit.A2710.Urows, Audit.A2710.Utot, Audit.A2710.UH, Audit.A2710s17.uotPlanSum, Audit.A2710s17.uotEntropy]; first | rfl | tauto)
  | (simp [Audit.A2710.claim_17, Audit.A2710s17.claim_1, Audit.A2710.UPlan, Audit.A2710.Uok, Audit.A2710.Urows, Audit.A2710.Utot, Audit.A2710.UH, Audit.A2710s17.uotPlanSum, Audit.A2710s17.uotEntropy]; first | rfl | tauto | omega | linarith | norm_num | ring)

end Sub.S2710s17
