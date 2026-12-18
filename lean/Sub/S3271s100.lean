import Audit.A3271
import Audit.A3271s100

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3271s100

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3271.claim_100 ↔ Audit.A3271s100.claim_1 := by
  unfold Audit.A3271.claim_100 Audit.A3271s100.claim_1
  constructor
  · intro h n g hn
    exact (h n g hn).symm
  · intro h n g hn
    exact (h n g hn).symm

end Sub.S3271s100
