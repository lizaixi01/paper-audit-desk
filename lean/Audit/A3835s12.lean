import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s12

def claim_1 : Prop :=
  ∀ (n k : ℕ) (δ m μ : ℝ),
    4 ≤ n →
    k ≤ n →
    0 ≤ δ →
    0 ≤ m →
    2 * m / (n : ℝ) = δ + (k : ℝ) / (n : ℝ) →
    (k : ℝ) * ((n : ℝ) - (k : ℝ)) / (n : ℝ) ^ 2 >
      2 * m / ((n : ℝ) * (m + (n : ℝ))) +
        1 / (4 * (m + (n : ℝ)) ^ 2) →
    μ ^ 2 ≥
      (k : ℝ) * ((n : ℝ) - (k : ℝ)) / (n : ℝ) ^ 2 +
        (2 * m / (n : ℝ)) ^ 2 →
    μ - 2 * m / (n : ℝ) > 1 / (2 * m + 2 * (n : ℝ))

end Audit.A3835s12
