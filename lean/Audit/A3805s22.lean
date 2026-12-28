import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3805s22

noncomputable def fprime (a b c t : ℝ) : ℝ :=
  Real.log ((a + b) / (a * (c + 1) + b))
    + Real.log (c + 1) * Real.log (a + b) / Real.log a
    - Real.log (c + 1) * Real.log (1 + b) /
        (Real.log a * (1 + (a - 1) / Real.rpow (b + 1) t))
    - Real.log ((a * (c + 1) + b) / (a * (c + 1))) /
        (Real.rpow ((a * (c + 1) + b) / (a * (c + 1))) t * ((c + 1) / c) - 1)

noncomputable def mfun (a b c t : ℝ) : ℝ :=
  Real.rpow ((a * (c + 1) + b) / (a * (c + 1))) t - c / (c + 1)

def claim_1 : Prop :=
  ∀ a b c t : ℝ,
    1 < a →
    0 < b →
    0 < c →
    1 < t →
    deriv (fun s : ℝ => mfun a b c s * fprime a b c s) t ≤ 0

end Audit.A3805s22
