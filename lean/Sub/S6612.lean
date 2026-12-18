import Audit.A4346
import Audit.A4346s22

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6612

open Audit.A4346

theorem solution : Audit.A4346.claim_22 ↔ Audit.A4346s22.claim_1 := by
  rfl

end Sub.S6612
