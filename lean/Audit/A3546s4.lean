import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3546s4

def claim_1 : Prop :=
  ∀ (N ℓ : ℕ), 1 ≤ ℓ → ℓ ≤ N →
  ∀ (ξ b ξ' b' : ℕ → ℝ),
  (∀ k, ℓ ≤ k → k ≤ N → 0 < ξ k) →
  (∀ k, ℓ ≤ k → k ≤ N → 0 < b k) →
  (ξ' ℓ = b ℓ * ξ ℓ) →
  (∀ k, ℓ + 1 ≤ k → k ≤ N → ξ' k = b k * (ξ' (k - 1) + ξ k)) →
  (∀ k, ℓ + 1 ≤ k → k ≤ N → b' k = b k * ξ k * ξ' (k - 1) / (ξ (k - 1) * ξ' k)) →
  (∀ k, ℓ ≤ k → k ≤ N → 0 < ξ' k) →
  let η := fun k => ξ k / ξ (k - 1)
  let η' := fun k => ξ' k / ξ' (k - 1)
  let ζ := fun k => ξ' k / ξ k
  ζ ℓ = b ℓ ∧
  (∀ k, ℓ + 1 ≤ k → k ≤ N → η' k = b k * (1 + η k / ζ (k - 1))) ∧
  (∀ k, ℓ + 1 ≤ k → k ≤ N → ζ k = b k * (1 + ζ (k - 1) / η k)) ∧
  (∀ k, ℓ + 1 ≤ k → k ≤ N → b' k = (1 / ζ (k - 1) + 1 / η k)⁻¹)

end Audit.A3546s4
