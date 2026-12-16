import Mathlib.Order.Lattice
import Mathlib.Order.BoundedOrder.Basic
import Audit.A4907
import Audit.A4907s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4953

theorem solution : Audit.A4907.claim_2 ↔ Audit.A4907s2.claim_1 := by
  constructor
  · intro h L _ _ f h₁ h₂ h₃
    exact h L f ⟨h₁, h₂, h₃⟩
  · intro h L _ _ f hf
    exact h L f hf.ext hf.join hf.idem

end Sub.S4953
