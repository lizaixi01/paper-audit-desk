import Mathlib
import Audit.A3235
import Audit.A3235s13

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3235s13

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3235.claim_13 ↔ Audit.A3235s13.claim_1 := by
  unfold Audit.A3235.claim_13 Audit.A3235s13.claim_1 Audit.A3235.positiveGrid Audit.A3235.lnR Audit.A3235.fR Audit.A3235.productR Audit.A3235.rowMass Audit.A3235.colMass
  constructor
  · intro h m n hm hn L hL ρ
    letI : NeZero m := ⟨Nat.ne_of_gt hm⟩
    letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
    exact h m n L hL ρ
  · intro h m n _ _ L hL ρ
    exact h m n (NeZero.pos m) (NeZero.pos n) L hL ρ

end Sub.S3235s13
