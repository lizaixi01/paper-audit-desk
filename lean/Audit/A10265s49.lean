import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10265s49

def claim_1 : Prop :=
  ∀ (tau c0 s : ℝ),
    0 < tau →
    0 < c0 →
    0 < s →
    (∀ theta : ℝ, s - c0 * Real.sinh theta = 0 ↔ theta = Real.arsinh (s / c0)) ∧
    (∀ (theta : ℝ → ℝ),
      (∀ t : ℝ, HasDerivAt (fun t' => tau * theta t') (s - c0 * Real.sinh (theta t)) t) →
      theta 0 ≠ Real.arsinh (s / c0) →
      ∀ t : ℝ, theta t ≠ Real.arsinh (s / c0)) ∧
    (∀ (eps theta_f a b : ℝ),
      Real.sinh theta_f = (1 - eps) * s / c0 →
      a * b = c0 * Real.sinh theta_f →
      a * b = (1 - eps) * s)

end Audit.A10265s49
