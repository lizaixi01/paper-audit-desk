import Audit.A5313
import Audit.A5313s64

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5313s64

set_option maxHeartbeats 100000 in
theorem solution : Audit.A5313.claim_64 ↔ Audit.A5313s64.claim_1 := by
  unfold Audit.A5313.claim_64 Audit.A5313s64.claim_1
  constructor
  · intro h epsilon he
    exact not_le.mp (h epsilon he.1 he.2)
  · intro h epsilon hlo hhi
    exact not_le.mpr (h epsilon ⟨hlo,hhi⟩)

end Sub.S5313s64
