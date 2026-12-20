import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3420s11

open scoped BigOperators
open MeasureTheory

def claim_1 : Prop :=
  ∀ z : ℝ, |z| < 1 →
    (∫ x in (-Real.pi)..Real.pi, ∫ y in (-Real.pi)..Real.pi,
      1/(1-z/2*(Real.cos x+Real.cos y))) =
    (∫ x in (-Real.pi)..Real.pi, ∫ y in (-Real.pi)..Real.pi,
      1/(1-z*(Real.cos x*Real.cos y)))

end Audit.A3420s11
