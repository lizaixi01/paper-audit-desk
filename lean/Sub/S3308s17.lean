import Mathlib
import Audit.A3308
import Audit.A3308s17

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3308s17

open Set Filter

set_option maxHeartbeats 100000 in

theorem solution : Audit.A3308.claim_17 ↔ Audit.A3308s17.claim_1 := by
  unfold Audit.A3308.claim_17 Audit.A3308s17.claim_1
  constructor
  · intro first m n hm hn L ρ h hρ
    letI : NeZero m := ⟨hm.ne'⟩
    letI : NeZero n := ⟨hn.ne'⟩
    exact first m n L h ρ hρ
  · intro second m n _ _ L h ρ hρ
    exact second m n (Nat.pos_of_ne_zero (NeZero.ne m)) (Nat.pos_of_ne_zero (NeZero.ne n))
      L ρ h hρ

end Sub.S3308s17
