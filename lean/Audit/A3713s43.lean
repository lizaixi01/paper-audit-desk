import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3713s43

def claim_1 : Prop :=
  ∀ (k r ℓ scard : ℕ) (s t : ℕ → ℕ),
    0 < r →
    0 < k →
    1 ≤ ℓ →
    k ≤ ℓ * r →
    ℓ ≥ ⌈(k : ℚ) / (r : ℚ)⌉₊ →
    (∀ i ∈ Finset.Icc 1 (ℓ - 1), s i ≤ r + 1) →
    (∀ i ∈ Finset.Icc 1 (ℓ - 1), t i + 1 ≤ s i) →
    ((∑ i ∈ Finset.Icc 1 (ℓ - 1), t i : ℕ) : ℤ) ≤ (k : ℤ) - 2 →
    1 ≤ t ℓ →
    t ℓ ≤ s ℓ →
    (∑ i ∈ Finset.Icc 1 ℓ, t i) = k →
    scard = ∑ i ∈ Finset.Icc 1 ℓ, s i ∧
    (∑ i ∈ Finset.Icc 1 (ℓ - 1), (t i + 1)) + t ℓ ≤ scard ∧
    ((∑ i ∈ Finset.Icc 1 (ℓ - 1), (t i + 1)) + t ℓ : ℤ) = (k : ℤ) + (⌈(k : ℚ) / (r : ℚ)⌉₊ : ℤ) - 2

end Audit.A3713s43
