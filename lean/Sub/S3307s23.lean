import Audit.A3307
import Audit.A3307s23

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3307s23

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3307.claim_23 ↔ Audit.A3307s23.claim_1 := by
  unfold Audit.A3307.claim_23 Audit.A3307s23.claim_1
  rfl

end Sub.S3307s23
