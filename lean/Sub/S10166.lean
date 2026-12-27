import Audit.A10056
import Audit.A10056s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10166

theorem solution : Audit.A10056.claim_3 ↔ Audit.A10056s3.claim_1 := by
  constructor <;> intro h <;> exact h

end Sub.S10166
