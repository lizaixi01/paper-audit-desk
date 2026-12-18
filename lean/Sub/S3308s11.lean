import Mathlib
import Audit.A3308
import Audit.A3308s11

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3308s11

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3308.claim_11 ↔ Audit.A3308s11.claim_1 := by
  unfold Audit.A3308.claim_11 Audit.A3308s11.claim_1 Audit.A3308.positiveGrid Audit.A3308.lnR Audit.A3308.fR Audit.A3308.productR Audit.A3308.rowMass Audit.A3308.colMass
  constructor
  · intro h m n hm hn L hL ρ
    letI : NeZero m := ⟨Nat.ne_of_gt hm⟩
    letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
    exact h m n L hL ρ
  · intro h m n _ _ L hL ρ
    exact h m n (NeZero.pos m) (NeZero.pos n) L hL ρ

end Sub.S3308s11
