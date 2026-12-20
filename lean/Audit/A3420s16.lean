import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3420s16

open scoped BigOperators
open MeasureTheory

def diamondCoeff (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (n+1), (n.choose j)^2*(2*j).choose j*(2*n-2*j).choose (n-j)
def claim_1 : Prop :=
  ∀ n : ℕ, (1/(2*Real.pi)^3) *
      (∫ x in (-Real.pi)..Real.pi, ∫ y in (-Real.pi)..Real.pi, ∫ z in (-Real.pi)..Real.pi,
        (4*(Real.cos x*Real.cos y+Real.cos y*Real.cos z+Real.cos x*Real.cos z))^n) =
    ∑ j ∈ Finset.range (n+1), (n.choose j : ℝ)*(-4:ℝ)^(n-j)*(diamondCoeff j:ℝ)

end Audit.A3420s16
