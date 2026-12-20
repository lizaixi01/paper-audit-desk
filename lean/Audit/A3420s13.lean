import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3420s13

open scoped BigOperators
open MeasureTheory

def honeyCoeff (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (n+1), (n.choose j)^2*(2*j).choose j
def claim_1 : Prop :=
  ∀ n : ℕ, (1/(2*Real.pi)^2) *
      (∫ x in (-Real.pi)..Real.pi, ∫ y in (-Real.pi)..Real.pi,
        (2*(Real.cos x+Real.cos y+Real.cos (x+y)))^n) =
    ∑ j ∈ Finset.range (n+1), (n.choose j : ℝ)*(-3:ℝ)^(n-j)*(honeyCoeff j:ℝ)

end Audit.A3420s13
