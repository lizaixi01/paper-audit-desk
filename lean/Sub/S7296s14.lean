import Mathlib
import Audit.A7296
import Audit.A7296s14

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7296s14

open PowerSeries

set_option maxHeartbeats 100000 in
theorem w_bridge (n : ℕ) (l : ℂ) :
    Audit.A7296.smkW n l = Audit.A7296s14.wNumber n l := by
  simp only [Audit.A7296.smkW,Audit.A7296.smkWbase,Audit.A7296.smkExp,Audit.A7296s14.wNumber,Audit.A7296s14.evenSum,map_ofNat,rescale_one,RingHom.id_apply]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A7296.claim_14 ↔ Audit.A7296s14.claim_1 := by
  unfold Audit.A7296.claim_14 Audit.A7296s14.claim_1
  simp only [w_bridge]

end Sub.S7296s14
