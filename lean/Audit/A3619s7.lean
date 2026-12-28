import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3619s7

def claim_1 : Prop :=
  ∀ (β : ℝ) (γ : ℕ → ℝ),
    0 < β →
    β < 1 →
    (∀ k : ℕ, 0 < γ k) →
    Filter.Tendsto γ Filter.atTop (nhds 0) →
    Filter.Tendsto
      (fun k : ℕ => ∑ ℓ ∈ Finset.range (k + 1), β ^ (k - ℓ) * γ ℓ)
      Filter.atTop (nhds 0)

end Audit.A3619s7
