import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10265s50

def claim_1 : Prop :=
  ∀ (c0 s eps theta_f : ℝ),
    0 < c0 →
    0 ≤ s →
    0 < eps →
    eps < 1 →
    Real.sinh theta_f = (1 - eps) * s / c0 →
    c0 * Real.sinh theta_f = (1 - eps) * s

end Audit.A10265s50
