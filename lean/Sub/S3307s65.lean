import Audit.A3307
import Audit.A3307s65

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3307s65

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3307.claim_65 ↔ Audit.A3307s65.claim_1 := by
  unfold Audit.A3307.claim_65 Audit.A3307s65.claim_1
  rfl

end Sub.S3307s65
