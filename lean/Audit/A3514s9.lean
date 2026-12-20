import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3514s9

open scoped BigOperators

def claim_1 : Prop :=
  ∀ η : ℝ, 0 < η → let δ := η / (2+η); (1+δ)/(1-δ) = 1+η

end Audit.A3514s9
