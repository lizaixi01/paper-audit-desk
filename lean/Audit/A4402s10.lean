import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4402s10

def claim_1 : Prop :=
  ∀ r ∈ Set.Icc (0:ℝ) 1, ∀ s : ℝ, 0 < s →
    let x := 9 - 9*r - s
    let y := 3 - s
    let z := -s
    (0 < x+y+z ∧ 0 < x*y+x*z+y*z) ↔ s < 4-3*r-Real.sqrt (9*r^2-15*r+7)

end Audit.A4402s10
