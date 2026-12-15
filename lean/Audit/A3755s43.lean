import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3755s43

def claim_1 : Prop :=
  ∀ (k r ℓ S_card : ℕ) (s t : ℕ → ℕ),
    0 < k →
    0 < r →
    0 < ℓ →
    ⌈(k : ℚ) / (r : ℚ)⌉₊ ≤ ℓ →
    (∀ i : ℕ, 1 ≤ i → i < ℓ → s i ≤ r + 1) →
    (∀ i : ℕ, 1 ≤ i → i < ℓ → t i + 1 ≤ s i) →
    1 ≤ t ℓ →
    t ℓ ≤ s ℓ →
    (∑ i ∈ Finset.range ℓ, t (i + 1)) = k - 1 →
    S_card = ∑ i ∈ Finset.range ℓ, s (i + 1) →
    S_card = ∑ i ∈ Finset.range ℓ, s (i + 1) ∧
    (∑ i ∈ Finset.range (ℓ - 1), (t (i + 1) + 1)) + t ℓ ≤
      ∑ i ∈ Finset.range ℓ, s (i + 1) ∧
    (∑ i ∈ Finset.range (ℓ - 1), (t (i + 1) + 1)) + t ℓ =
      k + ⌈(k : ℚ) / (r : ℚ)⌉₊ - 2

end Audit.A3755s43
