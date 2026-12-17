import Mathlib
import Audit.A3919
import Audit.A3919s14

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3919s14

open Set Filter

set_option maxHeartbeats 100000 in

theorem solution : Audit.A3919.claim_14 ↔ Audit.A3919s14.claim_1 := by
  unfold Audit.A3919.claim_14 Audit.A3919s14.claim_1
  constructor
  · intro first m n hm hn L ρ p h hρ
    letI : NeZero m := ⟨hm.ne'⟩
    letI : NeZero n := ⟨hn.ne'⟩
    exact first m n L h ρ p hρ
  · intro second m n _ _ L h ρ p hρ
    exact second m n (Nat.pos_of_ne_zero (NeZero.ne m)) (Nat.pos_of_ne_zero (NeZero.ne n))
      L ρ p h hρ

end Sub.S3919s14
