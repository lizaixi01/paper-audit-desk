import Mathlib
import Audit.A10236
import Audit.A10236s34

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10236s34

theorem solution : Audit.A10236.claim_34 ↔ Audit.A10236s34.claim_1 := by
  try unfold Audit.A10236.claim_34 Audit.A10236s34.claim_1
  aesop

end Sub.S10236s34
