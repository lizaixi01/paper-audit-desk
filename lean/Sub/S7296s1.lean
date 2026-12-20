import Mathlib
import Audit.A7296
import Audit.A7296s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7296s1

open PowerSeries

set_option maxHeartbeats 100000 in
theorem first_bridge (n k : ℕ) (l : ℂ) :
    Audit.A7296.smkY1 n k l = Audit.A7296s1.firstNumber n k l := by
  simp only [Audit.A7296.smkY1,Audit.A7296.smkExp,Audit.A7296s1.firstNumber,rescale_one,RingHom.id_apply]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A7296.claim_1 ↔ Audit.A7296s1.claim_1 := by
  unfold Audit.A7296.claim_1 Audit.A7296s1.claim_1
  simp only [first_bridge]

end Sub.S7296s1
