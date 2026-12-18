import Audit.A3673
import Audit.A3673s28

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3673s28

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3673.claim_28 ↔ Audit.A3673s28.claim_1 := by
  unfold Audit.A3673.claim_28 Audit.A3673s28.claim_1
  rfl

end Sub.S3673s28
