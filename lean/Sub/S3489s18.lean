import Audit.A3489
import Audit.A3489s18

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3489s18

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3489.claim_18 ↔ Audit.A3489s18.claim_1 := by
  unfold Audit.A3489.claim_18 Audit.A3489s18.claim_1
  constructor
  · intro h N m k b hn hm hk hk'
    exact (h N m k b hn hm hk hk').symm
  · intro h N m k b hn hm hk hk'
    exact (h N m k b hn hm hk hk').symm

end Sub.S3489s18
