import Mathlib
import Audit.A2000
import Audit.A2000s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2000s1

set_option maxHeartbeats 30000 in
theorem solution : Audit.A2000.claim_1 ↔ Audit.A2000s1.claim_1 := by
  first
  | rfl
  | exact Iff.rfl
  | (dsimp only [Audit.A2000.claim_1, Audit.A2000s1.claim_1]; rfl)
  | (simp only [Audit.A2000.claim_1, Audit.A2000s1.claim_1]; first | rfl | tauto)
  | (dsimp only [Audit.A2000.claim_1, Audit.A2000s1.claim_1, Audit.A2000.binaryCode, Audit.A2000.binaryDual, Audit.A2000.annihilatorOfZeroIdeal, Audit.A2000.countI, Audit.A2000.countJ, Audit.A2000.factor, Audit.A2000s1.repVals, Audit.A2000s1.principalSize, Audit.A2000s1.sSet, Audit.A2000s1.mSet, Audit.A2000s1.inI, Audit.A2000s1.inJ, Audit.A2000s1.codeWhole, Audit.A2000s1.codePerp, Audit.A2000s1.codeCard, Audit.A2000s1.bCard]; rfl)
  | (simp only [Audit.A2000.claim_1, Audit.A2000s1.claim_1, Audit.A2000.binaryCode, Audit.A2000.binaryDual, Audit.A2000.annihilatorOfZeroIdeal, Audit.A2000.countI, Audit.A2000.countJ, Audit.A2000.factor, Audit.A2000s1.repVals, Audit.A2000s1.principalSize, Audit.A2000s1.sSet, Audit.A2000s1.mSet, Audit.A2000s1.inI, Audit.A2000s1.inJ, Audit.A2000s1.codeWhole, Audit.A2000s1.codePerp, Audit.A2000s1.codeCard, Audit.A2000s1.bCard]; first | rfl | tauto)
  | (simp [Audit.A2000.claim_1, Audit.A2000s1.claim_1, Audit.A2000.binaryCode, Audit.A2000.binaryDual, Audit.A2000.annihilatorOfZeroIdeal, Audit.A2000.countI, Audit.A2000.countJ, Audit.A2000.factor, Audit.A2000s1.repVals, Audit.A2000s1.principalSize, Audit.A2000s1.sSet, Audit.A2000s1.mSet, Audit.A2000s1.inI, Audit.A2000s1.inJ, Audit.A2000s1.codeWhole, Audit.A2000s1.codePerp, Audit.A2000s1.codeCard, Audit.A2000s1.bCard]; first | rfl | tauto | omega | linarith | norm_num | ring)

end Sub.S2000s1
