import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3500s14

noncomputable def a : ℝ := (Real.sqrt 2 - 1)/2
noncomputable def b : ℝ := (Real.sqrt 2 - 2)/2
noncomputable def c : ℝ := Real.sqrt 2 - 1
def claim_1 : Prop := ∀ x y : ℝ, 0 ≤ x*(a*x+b*y)+y*(b*x+c*y)

end Audit.A3500s14
