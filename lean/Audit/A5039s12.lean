import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5039s12

/-- Proposition 6 of 2004.03593v1. -/
def claim_1 : Prop :=
  ∀ a1 b1 a2 b2 : ℝ,
    0 ≤ a1 → a1 ≤ b1 → b1 ≤ 1 →
    0 ≤ a2 → a2 ≤ b2 → b2 ≤ 1 →
    min a1 a2 = min b1 b2 →
    a1 = b1 ∨ a2 = b2

end Audit.A5039s12
