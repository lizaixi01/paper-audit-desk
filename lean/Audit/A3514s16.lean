import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3514s16

open scoped BigOperators

def claim_1 : Prop :=
  ∀ (u ε K : ℝ), 0 < u → 0 < ε → ε ≤ 1 → 1+ε < K → ε^2*u/(K*Real.log K) < 2*ε*u/K

end Audit.A3514s16
