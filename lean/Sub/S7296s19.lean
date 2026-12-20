import Mathlib
import Audit.A7296
import Audit.A7296s19

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7296s19

open PowerSeries

set_option maxHeartbeats 100000 in
theorem second_bridge (n k : ℕ) (l : ℂ) :
    Audit.A7296.smkY2 n k l = Audit.A7296s19.secondNumber n k l := by
  simp only [Audit.A7296.smkY2,Audit.A7296.smkExp,Audit.A7296s19.secondNumber,Audit.A7296s19.evenSum,rescale_one,RingHom.id_apply,map_ofNat]

set_option maxHeartbeats 100000 in
theorem w_bridge (n k : ℕ) (l : ℂ) :
    Audit.A7296.smkWneg n k l = Audit.A7296s19.wNeg n k l := by
  simp only [Audit.A7296.smkWneg,Audit.A7296.smkWbase,Audit.A7296.smkExp,Audit.A7296s19.wNeg,Audit.A7296s19.evenSum,rescale_one,RingHom.id_apply,map_ofNat]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A7296.claim_19 ↔ Audit.A7296s19.claim_1 := by
  unfold Audit.A7296.claim_19 Audit.A7296s19.claim_1
  simp only [second_bridge,w_bridge]

end Sub.S7296s19
