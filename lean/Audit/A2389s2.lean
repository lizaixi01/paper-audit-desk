import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2389s2

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (t θ : ℝ), |t| ≤ 1 / 10 → 0 < θ → θ < 1 →
    ((3 - θ) * t + 2) * t ^ 2 / (16 * (Real.sqrt (1 + θ * t)) ^ 5) > 0

end Audit.A2389s2
