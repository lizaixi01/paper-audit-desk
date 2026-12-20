import Mathlib
import Audit.A7296
import Audit.A7296s12

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7296s12

open PowerSeries

set_option maxHeartbeats 100000 in
theorem third_bridge (n k : ℕ) (l : ℂ) (a b : ℝ) :
    Audit.A7296.smkY3 n k l a b = Audit.A7296s12.thirdNumber n k l a b := by
  unfold Audit.A7296.smkY3 Audit.A7296.smkExp Audit.A7296s12.thirdNumber
  simp only [mul_assoc]

set_option maxHeartbeats 100000 in
theorem e_bridge (n k : ℕ) (l : ℂ) (x : ℝ) :
    Audit.A7296.smkEsnegx n k x l = Audit.A7296s12.secondEulerPolyNeg n k x l := by
  simp only [Audit.A7296.smkEsnegx,Audit.A7296.smkExp,Audit.A7296s12.secondEulerPolyNeg,Audit.A7296s12.evenSum,C_inv,rescale_one,RingHom.id_apply]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A7296.claim_12 ↔ Audit.A7296s12.claim_1 := by
  unfold Audit.A7296.claim_12 Audit.A7296s12.claim_1
  simp only [e_bridge,third_bridge]
  constructor
  · intro h n k hk l x hl
    exact h n k x l (Nat.ne_of_gt hk) hl
  · intro h n k x l hk hl
    exact h n k (Nat.pos_of_ne_zero hk) l x hl

end Sub.S7296s12
