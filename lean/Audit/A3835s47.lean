import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s47

def claim_1 : Prop :=
  ∀ (n k l : ℕ) (Δ μ : ℝ),
    k ≤ l →
    n ≥ 1 →
    Δ ≥ 1 →
    μ = ((k : ℝ) - (l : ℝ) + 1 + Real.sqrt (((k : ℝ) - (l : ℝ) + 1)^2 + 4 * (l : ℝ) * ((n : ℝ) - 1))) / 2 →
    μ < Δ →
    (Δ^2 - Δ * ((k : ℝ) - (l : ℝ) + 1) > (l : ℝ) * ((n : ℝ) - 1)) ∧
    (μ^2 - ((k : ℝ) + 1 - (l : ℝ)) * μ - ((n : ℝ) - 1) * (l : ℝ) = 0)

end Audit.A3835s47
