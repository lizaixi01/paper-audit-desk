import Audit.A3471
import Audit.A3471s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3471s4

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3471.claim_4 ↔ Audit.A3471s4.claim_1 := by
  unfold Audit.A3471.claim_4 Audit.A3471s4.claim_1
  rfl

end Sub.S3471s4
