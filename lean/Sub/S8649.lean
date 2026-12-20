import Audit.A4236
import Audit.A4236s17

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8649

-- Eq. (18). Transport the printed discriminant and the same polynomial
-- without using the truth or falsity of the proposed root formula.
theorem solution : Audit.A4236.claim_17 ↔ Audit.A4236s17.claim_1 := by
  constructor
  · intro h x₀ F₁ F₂ F₃ hn
    exact h F₁ F₂ F₃ x₀ hn
  · intro h F₁ F₂ F₃ x₀ hn
    exact h x₀ F₁ F₂ F₃ hn

end Sub.S8649
