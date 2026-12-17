import Mathlib
import Audit.A3235
import Audit.A3235s24

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3235s24

open Set Filter

set_option maxHeartbeats 100000 in

theorem solution : Audit.A3235.claim_24 ↔ Audit.A3235s24.claim_1 := by
  unfold Audit.A3235.claim_24 Audit.A3235s24.claim_1
  constructor
  · intro first m n hm hn L ρ h hρ
    letI : NeZero m := ⟨hm.ne'⟩
    letI : NeZero n := ⟨hn.ne'⟩
    exact first m n L h ρ hρ
  · intro second m n _ _ L h ρ hρ
    exact second m n (Nat.pos_of_ne_zero (NeZero.ne m)) (Nat.pos_of_ne_zero (NeZero.ne n))
      L ρ h hρ

end Sub.S3235s24
