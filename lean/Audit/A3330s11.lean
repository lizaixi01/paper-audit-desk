import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3330s11

open scoped BigOperators

def claim_1 : Prop :=
  ∀ x : ℝ, 0 < x → x < 1 → x < -Real.log (1-x)

end Audit.A3330s11
