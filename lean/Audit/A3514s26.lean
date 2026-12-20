import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3514s26

open scoped BigOperators

def claim_1 : Prop :=
  ∀ p : ℝ, 0 < p → p ≤ 1 → 0 ≤ Real.log (1/p)

end Audit.A3514s26
