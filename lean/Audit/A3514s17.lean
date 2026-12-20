import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3514s17

open scoped BigOperators

def claim_1 : Prop :=
  ∀ (n p ε K : ℝ), 0 < n*p → 0 < p → p < 1 → 0 < ε → p^(-ε) < K → let t := Real.log (1/p); ε^2*n*p*t/(K*Real.log K) < ε*n*p/K

end Audit.A3514s17
