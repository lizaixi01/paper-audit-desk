import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3345s13

def claim_1 : Prop :=
  ∀ n : ℤ, 0 < n → ∃ x₁ x₂ x₃ x₄ : ℤ, x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 + x₄ ^ 2 = n

end Audit.A3345s13
