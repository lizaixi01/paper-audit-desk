import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3420s15

open scoped BigOperators
open MeasureTheory

def claim_1 : Prop :=
  ∀ n : ℕ, (1/(2*Real.pi)^3) *
    (∫ x in (-Real.pi)..Real.pi, ∫ y in (-Real.pi)..Real.pi, ∫ z in (-Real.pi)..Real.pi,
      (8*(Real.cos x*Real.cos y*Real.cos z))^(2*n)) = ((2*n).choose n : ℝ)^3

end Audit.A3420s15
