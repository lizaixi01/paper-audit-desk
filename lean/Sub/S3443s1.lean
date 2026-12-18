import Audit.A3443
import Audit.A3443s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3443s1

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3443.claim_1 ↔ Audit.A3443s1.claim_1 := by
  unfold Audit.A3443.claim_1 Audit.A3443s1.claim_1
  exact Iff.rfl

end Sub.S3443s1
