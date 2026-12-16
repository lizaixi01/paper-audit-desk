import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3748s43

def case2_bound
    (k r ℓ : ℕ)
    (s t : ℕ → ℕ) : Prop :=
  0 < ℓ →
  0 < r →
  (∀ i : ℕ, i + 1 < ℓ → t i + 1 ≤ s i) →
  0 < t (ℓ - 1) →
  t (ℓ - 1) ≤ s (ℓ - 1) →
  (∑ i ∈ Finset.range ℓ, t i) = k →
  (k + r - 1) / r ≤ ℓ →
  (∑ i ∈ Finset.range ℓ, s i) ≥
      ∑ i ∈ Finset.range (ℓ - 1), (t i + 1) + t (ℓ - 1) ∧
    (∑ i ∈ Finset.range (ℓ - 1), (t i + 1) + t (ℓ - 1)) =
      k + (k + r - 1) / r - 2

def claim_1 : Prop :=
  ∀ (k r ℓ : ℕ) (s t : ℕ → ℕ), case2_bound k r ℓ s t

end Audit.A3748s43
