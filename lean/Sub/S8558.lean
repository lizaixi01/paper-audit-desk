import Audit.A1999

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8558

open Audit.A1999

theorem solution : Audit.A1999.claim_1 := by
  unfold claim_1
  decide +kernel

end Sub.S8558
