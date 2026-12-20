import Audit.A1999

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8559

open Audit.A1999

theorem solution : Audit.A1999.claim_2 := by
  unfold claim_2
  decide +kernel

end Sub.S8559
