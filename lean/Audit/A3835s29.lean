import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s29

noncomputable def P (n k x : ℝ) : ℝ :=
  x * (x - (k - (k + 1) / (n - 1))) - (k + 1) ^ 2 / (n - 1)

noncomputable def c (n k : ℝ) : ℝ :=
  k + (k + 4) / (n * (k + 3))

def claim_1 : Prop :=
  ∀ (n k μ : ℝ),
    4 ≤ n →
    k ≤ n - 2 →
    k ≤ μ →
    P n k μ ≥ 0 →
    P n k (c n k) < 0 →
    μ > c n k

end Audit.A3835s29
