import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3608s4

def claim_1 : Prop :=
  ∀ (n : ℕ) (q s : ℝ),
    0 < n →
    0 < q →
    (q : ℝ) / (n : ℝ) ≤ s →
    s ≤ q →
    let p : ℝ := (s - (q : ℝ) / (n : ℝ)) / (q - (q : ℝ) / (n : ℝ))
    let Rc : ℝ :=
      q / ((n : ℝ) * p ^ 2) *
        ((1 - p) ^ (n + 1) + ((n : ℝ) - 1) * p * (1 - p) - (1 - p) ^ 2)
    p ≠ 0 →
    let Ru : ℝ := q * (1 - s / q)
    Rc = q / ((n : ℝ) * p ^ 2) *
        ((1 - p) ^ (n + 1) + ((n : ℝ) - 1) * p * (1 - p) - (1 - p) ^ 2) ∧
      Rc < Ru

end Audit.A3608s4
