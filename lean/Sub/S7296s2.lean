import Mathlib
import Audit.A7296
import Audit.A7296s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7296s2

open PowerSeries

set_option maxHeartbeats 100000 in
theorem second_bridge (n k : ℕ) (l : ℂ) :
    Audit.A7296.smkY2 n k l = Audit.A7296s2.secondNumber n k l := by
  simp only [Audit.A7296.smkY2,Audit.A7296.smkExp,Audit.A7296s2.secondNumber,Audit.A7296s2.evenSum,rescale_one,RingHom.id_apply,map_ofNat]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A7296.claim_2 ↔ Audit.A7296s2.claim_1 := by
  unfold Audit.A7296.claim_2 Audit.A7296s2.claim_1
  simp only [second_bridge,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast]

end Sub.S7296s2
