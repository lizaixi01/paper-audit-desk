import Mathlib
import Audit.A3235
import Audit.A3235s7

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3235s7

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3235.claim_7 ↔ Audit.A3235s7.claim_1 := by
  unfold Audit.A3235.claim_7 Audit.A3235s7.claim_1 Audit.A3235.positiveGrid Audit.A3235.rowMass Audit.A3235.colMass Audit.A3235.bh Audit.A3235s7.h
  constructor
  · intro h m n hm hn x y hx hy L hL
    letI : NeZero m := ⟨Nat.ne_of_gt hm⟩
    letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
    exact h m n L hL x y hx hy
  · intro h m n _ _ L hL x y hx hy
    exact h m n (NeZero.pos m) (NeZero.pos n) x y hx hy L hL

end Sub.S3235s7
