import Audit.A1995

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8557

open Audit.A1995

theorem solution : Audit.A1995.claim_2 := by
  unfold claim_2 printedMaximum joinEdgeCount bracketThree bracketTwo
  decide

end Sub.S8557
