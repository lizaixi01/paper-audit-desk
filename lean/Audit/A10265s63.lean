import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10265s63

noncomputable def lambdaOne (n : ℕ) (tau s a : ℝ) : ℝ :=
  ((2 * (n : ℝ)) - 3) * ((1 / tau) * a ^ (2 * n - 4))
    - ((n : ℝ) - 2) * ((1 / tau) * s * a ^ (n - 3))

noncomputable def aOpt (n : ℕ) (s : ℝ) : ℝ :=
  Real.rpow s (1 / ((n : ℝ) - 1))

noncomputable def claim_1 : Prop :=
  ∀ (n : ℕ) (tau s : ℝ),
    3 ≤ n → 0 < tau → 0 ≤ s →
      lambdaOne n tau s (aOpt n s) =
        ((n : ℝ) - 1) * (1 / tau) *
          Real.rpow s ((2 * (n : ℝ) - 4) / ((n : ℝ) - 1))

end Audit.A10265s63
