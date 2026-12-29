import Mathlib
import Audit.A3064
import Audit.A3064s20

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3064s20

open Audit.A3064

private theorem same_y (n k : ℕ) {z : ℂ} (hz : z ≠ 0) :
    y2 n k z = Audit.A3064s20.y2 n k z := by
  rw [y2_eq_sum n k z hz,Audit.A3064s20.y2,one_div]
  push_cast
  rfl

theorem solution : Audit.A3064.claim_20 ↔ Audit.A3064s20.claim_1 := by
  constructor
  · intro h n k z t hk hz
    simpa only [same_y n k hz,same_y n (k-1) hz] using h n k z t hk hz
  · intro h n k z t hk hz
    simpa only [same_y n k hz,same_y n (k-1) hz] using h n k z t hk hz

end Sub.S3064s20
