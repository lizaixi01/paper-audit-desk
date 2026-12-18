import Audit.A3513
import Audit.A3513s6

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3513s6

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3513.claim_6 ↔ Audit.A3513s6.claim_1 := by
  unfold Audit.A3513.claim_6 Audit.A3513s6.claim_1
  constructor
  · intro h V _ G θ hd ht hr hs
    exact h V G θ ht hr hd hs
  · intro h V _ G θ ht hr hd hs
    exact h V G θ hd ht hr hs

end Sub.S3513s6
