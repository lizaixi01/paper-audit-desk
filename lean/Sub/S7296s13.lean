import Mathlib
import Audit.A7296
import Audit.A7296s13

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7296s13

open PowerSeries

set_option maxHeartbeats 100000 in
theorem third_bridge (n k : ℕ) (l : ℂ) (a b : ℝ) :
    Audit.A7296.smkY3 n k l a b = Audit.A7296s13.thirdNumber n k l a b := by
  unfold Audit.A7296.smkY3 Audit.A7296.smkExp Audit.A7296s13.thirdNumber
  simp only [mul_assoc]

set_option maxHeartbeats 100000 in
theorem exp_zero_bridge : Audit.A7296.smkExp (0 : ℂ) = 1 := by
  unfold Audit.A7296.smkExp
  ext n
  cases n with
  | zero => simp [coeff_rescale,coeff_exp]
  | succ k => simp [coeff_rescale,coeff_exp]

set_option maxHeartbeats 100000 in
theorem e_bridge (n k : ℕ) (l : ℂ) :
    Audit.A7296.smkEsneg n k l = Audit.A7296s13.secondEulerNeg n k l := by
  unfold Audit.A7296.smkEsneg Audit.A7296.smkEsnegx Audit.A7296s13.secondEulerNeg Audit.A7296s13.evenSum
  rw [Complex.ofReal_zero,exp_zero_bridge,mul_one,C_inv]
  simp only [Audit.A7296.smkExp,rescale_one,RingHom.id_apply]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A7296.claim_13 ↔ Audit.A7296s13.claim_1 := by
  unfold Audit.A7296.claim_13 Audit.A7296s13.claim_1
  simp only [e_bridge,third_bridge,neg_div]

end Sub.S7296s13
