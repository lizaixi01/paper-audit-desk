import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3770s31

noncomputable def c (n k : ℝ) : ℝ := (n * k - 1) / n + 1 / (n * (k + 3))

def claim_1 : Prop :=
  ∀ n k : ℝ, 4 ≤ n → 2 ≤ k → k ≤ n - 2 →
    c n k = k - (k + 1) / (n * (k + 2))

end Audit.A3770s31
