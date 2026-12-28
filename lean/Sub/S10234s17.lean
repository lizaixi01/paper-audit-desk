import Mathlib
import Audit.A10234
import Audit.A10234s17

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10234s17

theorem solution : Audit.A10234.claim_17 ↔ Audit.A10234s17.claim_1 := by
  constructor
  · intro h d hd
    exact ⟨rfl, h d hd⟩
  · intro h d hd
    exact (h d hd).2

end Sub.S10234s17
