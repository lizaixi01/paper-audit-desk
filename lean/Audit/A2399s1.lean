import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2399s1

def claim_1 : Prop :=
  ∀ (n : ℕ) (p : Fin n → ℝ) (C : Fin n → ℝ),
    (∀ j, 0 ≤ p j) →
    (∀ i j : Fin n, i < j → p j ≤ p i) →
    (∀ j : Fin n, C j = ∑ i : Fin n, if i ≤ j then 1 + p i else 0) →
    (∑ j : Fin n, C j = ∑ j : Fin n, ((j : ℕ) + 1) * (1 + p j)) ∧
      (∑ j : Fin n, ((j : ℕ) + 1) * (1 + p j) =
        (n : ℝ) * ((n : ℝ) + 1) / 2 + ∑ j : Fin n, p j)

end Audit.A2399s1
