import Audit.A3490
import Audit.A3490s15

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3490s15

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3490.claim_15 ↔ Audit.A3490s15.claim_1 := by
  unfold Audit.A3490.claim_15 Audit.A3490s15.claim_1
  rfl

end Sub.S3490s15
