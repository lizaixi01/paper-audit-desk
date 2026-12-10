import Mathlib
import Audit.A1416
import Audit.A1423

set_option autoImplicit false

namespace Sub.S1535

theorem solution : Audit.A1416.claim_2 ↔ Audit.A1423.claim_2 := by
  unfold Audit.A1416.claim_2 Audit.A1423.claim_2
  simp only [sq]

end Sub.S1535
