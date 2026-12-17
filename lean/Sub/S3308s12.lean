import Mathlib
import Audit.A3308
import Audit.A3308s12

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3308s12

open Set Filter

set_option maxHeartbeats 100000 in

theorem solution : Audit.A3308.claim_12 ↔ Audit.A3308s12.claim_1 := by
  unfold Audit.A3308.claim_12 Audit.A3308s12.claim_1
  constructor
  · intro first m n hm hn L ρ h hρ
    letI : NeZero m := ⟨hm.ne'⟩
    letI : NeZero n := ⟨hn.ne'⟩
    obtain ⟨hd,hr⟩ := first m n L h ρ hρ
    exact ⟨⟨fun k t ht => (hd k t ht).1, fun k t ht => (hd k t ht).2⟩,hr⟩
  · intro second m n _ _ L h ρ hρ
    obtain ⟨⟨hd,hs⟩,hr⟩ := second m n (Nat.pos_of_ne_zero (NeZero.ne m))
      (Nat.pos_of_ne_zero (NeZero.ne n)) L ρ h hρ
    exact ⟨fun k t ht => ⟨hd k t ht,hs k t ht⟩,hr⟩

end Sub.S3308s12
