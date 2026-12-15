import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3759s43

def ceilDiv (k r : ℕ) : ℕ := (k + r - 1) / r

def claim_1 : Prop :=
  ∀ (k r ℓ : ℕ) (s t : ℕ → ℕ),
    r > 0 →
    ℓ > 0 →
    ℓ = ceilDiv k r →
    t ℓ ≥ 1 →
    (∑ i ∈ Finset.range ℓ, t i) + t ℓ = k - 1 →
    (∀ i, i < ℓ → s i ≥ t i + 1) →
    s ℓ ≥ t ℓ →
    (∑ i ∈ Finset.range ℓ, s i) ≥
        (∑ i ∈ Finset.range ℓ, (t i + 1)) + t ℓ ∧
      (∑ i ∈ Finset.range ℓ, (t i + 1)) + t ℓ =
        k + ceilDiv k r - 2

end Audit.A3759s43
