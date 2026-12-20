import Mathlib
import Audit.A7296
import Audit.A7296s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7296s3

open PowerSeries

set_option maxHeartbeats 100000 in
theorem third_bridge (n k : ℕ) (l : ℂ) (a b : ℝ) :
    Audit.A7296.smkY3 n k l a b = Audit.A7296s3.thirdNumber n k l a b := by
  unfold Audit.A7296.smkY3 Audit.A7296.smkExp Audit.A7296s3.thirdNumber
  simp only [mul_assoc]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A7296.claim_3 ↔ Audit.A7296s3.claim_1 := by
  unfold Audit.A7296.claim_3 Audit.A7296s3.claim_1
  simp only [third_bridge]

end Sub.S7296s3
