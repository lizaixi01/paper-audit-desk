import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s29

noncomputable def c (n k : ℕ) : ℝ :=
  (k : ℝ) + ((k : ℝ) + 4) / ((n : ℝ) * ((k : ℝ) + 3))

def claim_1 : Prop :=
  ∀ (n k : ℕ) (μ : ℝ),
    4 ≤ n →
    1 ≤ k →
    k ≤ n - 2 →
    (k : ℝ) ≤ μ →
    c n k < μ

end Audit.A3835s29
