import Mathlib
import Audit.A2706
import Audit.A2706s20

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2706s20

set_option maxHeartbeats 30000 in
theorem solution : Audit.A2706.claim_20 ↔ Audit.A2706s20.claim_1 := by
  first
  | rfl
  | exact Iff.rfl
  | (dsimp only [Audit.A2706.claim_20, Audit.A2706s20.claim_1]; rfl)
  | (simp only [Audit.A2706.claim_20, Audit.A2706s20.claim_1]; first | rfl | tauto)
  | (dsimp only [Audit.A2706.claim_20, Audit.A2706s20.claim_1, Audit.A2706.gaussBinom, Audit.A2706s20.normalizerOrder, Audit.A2706s20.kramerMesnerRows, Audit.A2706s20.kramerMesnerColumns, Audit.A2706s20.exactCoverColumnCount]; rfl)
  | (simp only [Audit.A2706.claim_20, Audit.A2706s20.claim_1, Audit.A2706.gaussBinom, Audit.A2706s20.normalizerOrder, Audit.A2706s20.kramerMesnerRows, Audit.A2706s20.kramerMesnerColumns, Audit.A2706s20.exactCoverColumnCount]; first | rfl | tauto)
  | (simp [Audit.A2706.claim_20, Audit.A2706s20.claim_1, Audit.A2706.gaussBinom, Audit.A2706s20.normalizerOrder, Audit.A2706s20.kramerMesnerRows, Audit.A2706s20.kramerMesnerColumns, Audit.A2706s20.exactCoverColumnCount]; first | rfl | tauto | omega | linarith | norm_num | ring)

end Sub.S2706s20
