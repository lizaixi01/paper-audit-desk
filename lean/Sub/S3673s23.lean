import Audit.A3673
import Audit.A3673s23

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3673s23

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3673.claim_23 ↔ Audit.A3673s23.claim_1 := by
  unfold Audit.A3673.claim_23 Audit.A3673s23.claim_1
  rfl

end Sub.S3673s23
