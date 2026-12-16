import Mathlib
import Audit.A3132
import Audit.A3132s9

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3132s9

open Audit.A3132 Audit.A3132s9 Equiv

theorem solution : Audit.A3132.claim_9 ↔ Audit.A3132s9.claim_1 := by
  rfl

end Sub.S3132s9
