import Mathlib
import Audit.A7296
import Audit.A7296s20

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7296s20

open PowerSeries

set_option maxHeartbeats 100000 in
theorem exp_zero_bridge : Audit.A7296.smkExp (0 : ℂ) = 1 := by
  unfold Audit.A7296.smkExp
  ext n
  cases n with
  | zero => simp [coeff_rescale,coeff_exp]
  | succ k => simp [coeff_rescale,coeff_exp]

set_option maxHeartbeats 100000 in
theorem exp_one_bridge : Audit.A7296.smkExp 1 = exp ℂ := by
  simp only [Audit.A7296.smkExp,rescale_one,RingHom.id_apply]

set_option maxHeartbeats 100000 in
theorem apostol_second_bridge (n k : ℕ) (l : ℂ) :
    Audit.A7296.smkEsneg n k l = Audit.A7296s20.secondEulerNeg n k l := by
  unfold Audit.A7296.smkEsneg Audit.A7296.smkEsnegx Audit.A7296s20.secondEulerNeg Audit.A7296s20.evenSum
  rw [Complex.ofReal_zero,exp_zero_bridge,mul_one,C_inv,exp_one_bridge]
  rfl

set_option maxHeartbeats 100000 in
theorem w_neg_bridge (n k : ℕ) (l : ℂ) :
    Audit.A7296.smkWneg n k l = Audit.A7296s20.wNeg n k l := by
  unfold Audit.A7296.smkWneg Audit.A7296.smkWbase Audit.A7296s20.wNeg Audit.A7296s20.evenSum
  rw [exp_one_bridge,show Audit.A7296.smkExp (-1) = rescale (-1) (exp ℂ) from rfl]
  rw [map_ofNat]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A7296.claim_20 ↔ Audit.A7296s20.claim_1 := by
  unfold Audit.A7296.claim_20 Audit.A7296s20.claim_1
  simp only [apostol_second_bridge,w_neg_bridge]

end Sub.S7296s20
