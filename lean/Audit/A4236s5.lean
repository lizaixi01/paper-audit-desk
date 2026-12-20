import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4236s5

-- The identity as printed, applied to the smooth factors of (7).
def claim_1 : Prop :=
  ∀ (A B p : ℝ → ℝ), ContDiff ℝ 2 A → ContDiff ℝ 2 B → ContDiff ℝ 2 p →
    ∀ x : ℝ,
    let y := fun t => t * (A t + B t * (Real.sin (p t))^2)
    deriv (deriv y) x =
      deriv (deriv A) x * x + 2 * deriv A x +
      deriv (deriv B) x * (Real.sin (p x))^2 * x +
      deriv B x * (2 * (Real.sin (p x))^2 + Real.sin (2*p x) * x) +
      B x * (deriv (deriv p) x * Real.sin (2*p x) * x +
      2 * (deriv p x)^2 * Real.cos (2*p x) * x +
      2 * deriv p x * Real.sin (2*p x))

end Audit.A4236s5
