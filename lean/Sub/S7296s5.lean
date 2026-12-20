import Mathlib
import Audit.A7296
import Audit.A7296s5

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7296s5

open PowerSeries

set_option maxHeartbeats 100000 in
theorem third_bridge (n k : ℕ) (l : ℂ) (a b : ℝ) :
    Audit.A7296.smkY3 n k l a b = Audit.A7296s5.thirdNumber n k l a b := by
  unfold Audit.A7296.smkY3 Audit.A7296.smkExp Audit.A7296s5.thirdNumber
  simp only [mul_assoc]

set_option maxHeartbeats 100000 in
theorem first_bridge (n k : ℕ) (l : ℂ) :
    Audit.A7296.smkY1 n k l = Audit.A7296s5.firstNumber n k l := by
  simp only [Audit.A7296.smkY1,Audit.A7296.smkExp,Audit.A7296s5.firstNumber,rescale_one,RingHom.id_apply]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A7296.claim_5 ↔ Audit.A7296s5.claim_1 := by
  unfold Audit.A7296.claim_5 Audit.A7296s5.claim_1
  simp only [third_bridge,first_bridge]

end Sub.S7296s5
