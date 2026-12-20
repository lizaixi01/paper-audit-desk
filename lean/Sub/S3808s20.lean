import Mathlib
import Audit.A3808
import Audit.A3808s20

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3808s20

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3808.claim_20 ↔ Audit.A3808s20.claim_1 := by
  constructor
  · intro h n w P hs hz hn hc hi
    exact h n ⟨w,hs,hz,hn⟩ P hc hi
  · intro h n G P hc hi
    exact h n G.weight P G.symmetric G.zeroLoop G.nonnegative hc hi

end Sub.S3808s20
