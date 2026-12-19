import Audit.A3755
import Audit.A3755s18

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3755s18

set_option maxHeartbeats 100000 in
set_option maxHeartbeats 100000 in
theorem solution : Audit.A3755.claim_18 ↔ Audit.A3755s18.claim_1 := by
  unfold Audit.A3755.claim_18 Audit.A3755s18.claim_1
  dsimp only
  constructor
  · intro h F _ _ I _ _ t r d u v hr ht hd1 hd2 hi hf hu hp hx hflat hdist hM S hS
    exact (h F I t r d u v hr ht hd1 hd2 hi hf hu hp hx hflat hdist hM S hS).symm
  · intro h F _ _ I _ _ t r d u v hr ht hd1 hd2 hi hf hu hp hx hflat hdist hM S hS
    exact (h F I t r d u v hr ht hd1 hd2 hi hf hu hp hx hflat hdist hM S hS).symm

end Sub.S3755s18
