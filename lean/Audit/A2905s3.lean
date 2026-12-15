import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2905s3

open Complex

noncomputable def jensen_rhs (f : ℂ → ℂ) (a : ℂ) (R : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ x in (0)..(2 * Real.pi), (Complex.log (f (a + R * Complex.exp (Complex.I * x)))).re
    - Real.log ‖f a‖

def claim_1 : Prop :=
  ∀ (f : ℂ → ℂ) (a : ℂ) (R : ℝ) (n : ℕ),
    R > 0 →
    DifferentiableOn ℂ f (Metric.closedBall a R) →
    f a ≠ 0 →
    ∀ z : Fin n → ℂ,
      (∀ k, f (z k) = 0 ∧ ‖z k - a‖ < R) →
      Real.log (R ^ n / ∏ k : Fin n, ‖z k - a‖) = jensen_rhs f a R

end Audit.A2905s3
