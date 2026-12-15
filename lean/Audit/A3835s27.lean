import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s27

noncomputable def c (n k : ℕ) : ℝ :=
  ((n : ℝ) * (k : ℝ) + 1) / (n : ℝ) + 1 / ((n : ℝ) * ((k : ℝ) + 3))

def claim_1 : Prop :=
  ∀ (n k m : ℕ) (μ : ℝ),
    4 ≤ n → 1 ≤ k → k + 2 ≤ n → 2 * (m : ℝ) = (n : ℝ) * (k : ℝ) + 1 →
    c n k = (k : ℝ) + ((k : ℝ) + 4) / ((n : ℝ) * ((k : ℝ) + 3)) ∧
      (μ > (2 * (m : ℝ)) / (n : ℝ) + 1 / (2 * (m : ℝ) + 2 * (n : ℝ)) ↔
        μ > c n k)

end Audit.A3835s27
