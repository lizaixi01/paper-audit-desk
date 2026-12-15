import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3791s43

def claim_1 : Prop :=
  ∀ (k r ℓ : ℕ) (s t : ℕ → ℕ),
    0 < k →
    0 < r →
    0 < ℓ →
    (∀ i, i < ℓ → s i ≤ r + 1) →
    (∀ i, i < ℓ → t i ≤ s i - 1) →
    (∀ i, i < ℓ → t i ≤ r) →
    1 ≤ t (ℓ - 1) →
    t (ℓ - 1) ≤ s (ℓ - 1) →
    (∑ i ∈ Finset.range ℓ, t i) = k - 1 →
    (ℓ : ℤ) ≥ (Nat.ceil ((k : ℝ) / (r : ℝ)) : ℤ) ∧
    (∑ i ∈ Finset.range ℓ, (s i : ℤ)) ≥
      (∑ i ∈ Finset.range (ℓ - 1), ((t i : ℤ) + 1)) +
        (t (ℓ - 1) : ℤ) ∧
    (∑ i ∈ Finset.range (ℓ - 1), ((t i : ℤ) + 1)) +
        (t (ℓ - 1) : ℤ) =
      (k : ℤ) + (Nat.ceil ((k : ℝ) / (r : ℝ)) : ℤ) - 2

end Audit.A3791s43
