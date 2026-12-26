import Audit.A9837
import Audit.A9837s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9919

open Audit.A9837

theorem solution : Audit.A9837.claim_1 ↔ Audit.A9837s1.claim_1 := by
  constructor
  · intro h m n p hm hn hp L w y hL hw sw hy
    letI : NeZero m := ⟨hm.ne'⟩
    letI : NeZero n := ⟨hn.ne'⟩
    letI : NeZero p := ⟨hp.ne'⟩
    simpa only [multiRows,multiR,scaledR,transR,meanR,gMean,Finset.sum_mul] using h m n p L hL w y ⟨hw,sw⟩ hy
  · intro h m n p im iN ip L hL w y hw hy
    simpa only [multiRows,multiR,scaledR,transR,meanR,gMean,Finset.sum_mul] using h m n p
      (Nat.pos_of_ne_zero im.out) (Nat.pos_of_ne_zero iN.out)
      (Nat.pos_of_ne_zero ip.out) L w y hL hw.1 hw.2 hy

end Sub.S9919
