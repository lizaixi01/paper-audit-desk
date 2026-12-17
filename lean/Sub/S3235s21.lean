import Mathlib
import Audit.A3235
import Audit.A3235s21

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3235s21

open Set Filter

set_option maxHeartbeats 100000 in

theorem solution : Audit.A3235.claim_21 ↔ Audit.A3235s21.claim_1 := by
  unfold Audit.A3235.claim_21 Audit.A3235s21.claim_1
  constructor
  · intro first m n hm hn L h
    letI : NeZero m := ⟨hm.ne'⟩
    letI : NeZero n := ⟨hn.ne'⟩
    exact first m n L h
  · intro second m n _ _ L h
    exact second m n (Nat.pos_of_ne_zero (NeZero.ne m)) (Nat.pos_of_ne_zero (NeZero.ne n))
      L h

end Sub.S3235s21
