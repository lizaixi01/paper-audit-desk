import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10265s48

noncomputable def hyperbolic_time (tau s c0 theta0 thetaf : ℝ) : ℝ :=
  tau * (∫ x in theta0..thetaf, (1 / (s - c0 * Real.sinh x)))

def claim_1 : Prop :=
  ∀ (tau s c0 theta0 thetaf : ℝ),
    0 < tau →
    0 < s →
    0 < c0 →
    theta0 < thetaf →
    (∀ x : ℝ, theta0 ≤ x → x ≤ thetaf → 0 < s - c0 * Real.sinh x) →
    hyperbolic_time tau s c0 theta0 thetaf =
      (tau / Real.sqrt (c0 ^ 2 + s ^ 2)) *
        (Real.log
            ((Real.sqrt (c0 ^ 2 + s ^ 2) + c0 + s * Real.tanh (thetaf / 2)) /
              (Real.sqrt (c0 ^ 2 + s ^ 2) - c0 - s * Real.tanh (thetaf / 2))) -
          Real.log
            ((Real.sqrt (c0 ^ 2 + s ^ 2) + c0 + s * Real.tanh (theta0 / 2)) /
              (Real.sqrt (c0 ^ 2 + s ^ 2) - c0 - s * Real.tanh (theta0 / 2))))

end Audit.A10265s48
