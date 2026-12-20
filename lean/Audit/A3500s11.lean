import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3500s11

open scoped BigOperators

def claim_1 : Prop :=
  ∀ (n : ℕ) (d p : Fin n → ℝ) (M : ℝ),
    (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 → (∀ i, d i ≤ M) →
      (∑ i, p i*d i) ≤ M

end Audit.A3500s11
