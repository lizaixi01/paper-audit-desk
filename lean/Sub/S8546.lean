import Audit.A1996

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8546

open Audit.A1996

theorem solution : Audit.A1996.claim_2 := by
  refine ⟨fun _ => 1, ?_, ?_⟩
  · intro h
    exact one_ne_zero (congrFun h 0)
  · funext i
    simp [Matrix.mulVec, dotProduct, weighted, degreeTwoVertex]

end Sub.S8546
