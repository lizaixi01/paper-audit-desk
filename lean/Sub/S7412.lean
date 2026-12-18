import Mathlib
import Audit.A1994

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7412

theorem solution : Audit.A1994.claim_2 := by
  refine ⟨?_, ?_, ?_⟩
  · exact Prod.ext (by norm_num [Audit.A1994.printedX])
      (by norm_num [Audit.A1994.printedY])
  · exact Prod.ext (by norm_num [Audit.A1994.tangentX, Audit.A1994.slope])
      (by norm_num [Audit.A1994.tangentY, Audit.A1994.tangentX, Audit.A1994.slope])
  · norm_num [Audit.A1994.printedX, Audit.A1994.printedY]

end Sub.S7412
