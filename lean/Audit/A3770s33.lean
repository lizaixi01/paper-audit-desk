import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3770s33

def claim_1 : Prop :=
  ∀ n k : ℕ, 4 ≤ n → 2 ≤ k → k ≤ n - 2 →
    (-2 : ℝ) / ((n : ℝ) * ((k : ℝ) + 2))
        + 1 / (n : ℝ) ^ 2 * (((k : ℝ) + 1) / ((k : ℝ) + 2)) ^ 2
        + ((k : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 1) * ((k : ℝ) + 2))
      = 1 / ((n : ℝ) ^ 2 * ((k : ℝ) + 2))
        * (-2 * (n : ℝ) + 2 * (k : ℝ) + 1 + 1 / ((k : ℝ) + 2)
          + ((k : ℝ) - 1) / ((n : ℝ) - 1))

end Audit.A3770s33
