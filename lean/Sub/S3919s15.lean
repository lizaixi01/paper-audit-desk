import Mathlib
import Audit.A3919
import Audit.A3919s15

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3919s15

open Set Filter

set_option maxHeartbeats 100000 in

theorem solution : Audit.A3919.claim_15 ↔ Audit.A3919s15.claim_1 := by
  unfold Audit.A3919.claim_15 Audit.A3919s15.claim_1
  constructor
  · intro first m n hm hn L h
    letI : NeZero m := ⟨hm.ne'⟩
    letI : NeZero n := ⟨hn.ne'⟩
    exact first m n L h
  · intro second m n _ _ L h
    exact second m n (Nat.pos_of_ne_zero (NeZero.ne m)) (Nat.pos_of_ne_zero (NeZero.ne n))
      L h

end Sub.S3919s15
