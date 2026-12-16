import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4478s1

def claim_1 : Prop :=
  ∀ (n : ℕ) (u w : Fin n → ℝ), (∑ i, u i) = (∑ i, w i) →
    ∃ c : ℝ, ∀ z : ℝ, (∑ i, (u i - z)^2) - (∑ i, (w i - z)^2) = c

end Audit.A4478s1
