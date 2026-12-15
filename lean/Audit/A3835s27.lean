import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s27

noncomputable def c (n k : ℝ) : ℝ :=
  (n * k + 1) / n + 1 / (n * (k + 3))

def claim_1 : Prop :=
  ∀ (n k m : ℕ) (μ : ℝ),
    4 ≤ n →
    k ≤ n - 2 →
    (2 * m : ℕ) = n * k + 1 →
    (μ > (2 * (m : ℝ)) / (n : ℝ) +
      1 / ((n : ℝ) * ((k : ℝ) + 1) + 2 * (n : ℝ)) ↔
      μ > c (n : ℝ) (k : ℝ)) ∧
    c (n : ℝ) (k : ℝ) = (k : ℝ) + ((k : ℝ) + 4) / ((n : ℝ) * ((k : ℝ) + 3))

end Audit.A3835s27
