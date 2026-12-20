import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3514s13

open scoped BigOperators

def claim_1 : Prop :=
  ∀ (p exponent : ℝ), 0 < p → p < 1 → Real.exp (-exponent*Real.log (1/p)) = p^exponent

end Audit.A3514s13
