import Mathlib
import Audit.A10219
import Audit.A10219s30

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10219s30

set_option maxHeartbeats 30000 in
theorem solution : Audit.A10219.claim_30 ↔ Audit.A10219s30.claim_1 := by
  first
  | rfl
  | exact Iff.rfl
  | (dsimp only [Audit.A10219.claim_30, Audit.A10219s30.claim_1]; rfl)
  | (simp only [Audit.A10219.claim_30, Audit.A10219s30.claim_1]; first | rfl | tauto)
  | (dsimp only [Audit.A10219.claim_30, Audit.A10219s30.claim_1, Audit.A10219.RMat, Audit.A10219.dists, Audit.A10219.Orth, Audit.A10219s30.euclideanDistanceMatrix]; rfl)
  | (simp only [Audit.A10219.claim_30, Audit.A10219s30.claim_1, Audit.A10219.RMat, Audit.A10219.dists, Audit.A10219.Orth, Audit.A10219s30.euclideanDistanceMatrix]; first | rfl | tauto)
  | (simp [Audit.A10219.claim_30, Audit.A10219s30.claim_1, Audit.A10219.RMat, Audit.A10219.dists, Audit.A10219.Orth, Audit.A10219s30.euclideanDistanceMatrix]; first | rfl | tauto | omega | linarith | norm_num | ring)

end Sub.S10219s30
