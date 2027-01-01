import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10234s43

open MeasureTheory

def claim_1 : Prop :=
  ∀ z : ℝ, |z| < 1 →
    (∫ t : ℝ, ∫ s : ℝ, Real.exp (-(t ^ 2) - s ^ 2 - 2 * z * t * s)) =
      Real.pi / Real.sqrt (1 - z ^ 2)

end Audit.A10234s43
