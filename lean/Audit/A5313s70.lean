import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5313s70

noncomputable def a (x : ℝ) : ℝ := if 0 < x then 1/2-x/2 else 1

def claim_1 : Prop := ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
  1-a x + a x*y = 1-(1-y)*a x ∧
  1-(1-y)*a x = (if 0 < x then (x+y-x*y+1)/2 else 1-x+x*y)

end Audit.A5313s70
