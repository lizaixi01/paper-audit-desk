import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3420s6

open scoped BigOperators
open MeasureTheory

def claim_1 : Prop :=
  ∀ n : ℕ, (2/Real.pi) * (∫ t in (0:ℝ)..1, t^(2*n)/Real.sqrt (1-t^2)) =
    ((2*n).choose n : ℝ)/(4:ℝ)^n

end Audit.A3420s6
