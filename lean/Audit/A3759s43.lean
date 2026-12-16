import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3759s43

noncomputable def paperRank {K : Type*} [Field K] {n : ℕ}
    (S : Set (Fin n → K)) : ℕ :=
  Module.finrank K (Submodule.span K S)

def claim_1 : Prop :=
  ∀ (K : Type*) [Field K] (n k r ℓ : ℕ)
    (T : ℕ → Set (Fin n → K)) (s t : ℕ → ℕ),
    0 < r → 0 < k → 0 < ℓ →
    paperRank (T (ℓ - 1)) = k →
    (∀ i < ℓ - 1, s i ≤ r + 1) →
    (∀ i < ℓ - 1, t i ≤ s i - 1) →
    1 ≤ t (ℓ - 1) →
    t (ℓ - 1) ≤ s (ℓ - 1) →
    (∑ i ∈ Finset.range ℓ, t i) = k →
    (k + r - 1) / r ≤ ℓ →
    (∑ i ∈ Finset.range ℓ, s i) ≥
        (∑ i ∈ Finset.range (ℓ - 1), (t i + 1)) + t (ℓ - 1) ∧
      (∑ i ∈ Finset.range (ℓ - 1), (t i + 1)) + t (ℓ - 1) =
        k + (k + r - 1) / r - 2

end Audit.A3759s43
