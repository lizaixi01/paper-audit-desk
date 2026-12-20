import Audit.A1991

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8555

open Audit.A1991

theorem solution : Audit.A1991.claim_1 := by
  intro n A P z hU hPA hz
  obtain ⟨U, hu⟩ := hU
  have hc : Commute P A := hPA
  have hf : P * walkMatrix n A z = walkMatrix n A z := by
    funext i j
    change (P.mulVec ((A ^ j.val).mulVec z)) i = ((A ^ j.val).mulVec z) i
    rw [Matrix.mulVec_mulVec, (hc.pow_right j.val).eq, ← Matrix.mulVec_mulVec, hz]
  calc
    P = P * (walkMatrix n A z * U) := by rw [hu, mul_one]
    _ = 1 := by rw [← mul_assoc, hf, hu]

end Sub.S8555
