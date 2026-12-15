import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3836s43

def claim_1 : Prop :=
  ∀ (k r ℓ : ℕ) (s t : ℕ → ℕ) (cardS : ℕ),
    0 < k →
    0 < r →
    1 ≤ ℓ →
    Nat.ceil ((k : ℚ) / (r : ℚ)) ≤ ℓ →
    (∀ i ∈ Finset.Ico 1 ℓ, s i ≤ r + 1) →
    (∀ i ∈ Finset.Ico 1 ℓ, t i + 1 ≤ s i) →
    t ℓ ≤ s ℓ →
    1 ≤ t ℓ →
    (∑ i ∈ Finset.Ico 1 (ℓ + 1), (t i : ℤ)) = (k : ℤ) →
    cardS = ∑ i ∈ Finset.Ico 1 (ℓ + 1), s i →
    (cardS : ℤ) = ∑ i ∈ Finset.Ico 1 (ℓ + 1), (s i : ℤ) ∧
    (∑ i ∈ Finset.Ico 1 (ℓ + 1), (s i : ℤ)) ≥
      (∑ i ∈ Finset.Ico 1 ℓ, ((t i : ℤ) + 1)) + (t ℓ : ℤ) ∧
    ((∑ i ∈ Finset.Ico 1 ℓ, ((t i : ℤ) + 1)) + (t ℓ : ℤ)) =
      (k : ℤ) + (Nat.ceil ((k : ℚ) / (r : ℚ)) : ℤ) - 2

end Audit.A3836s43
