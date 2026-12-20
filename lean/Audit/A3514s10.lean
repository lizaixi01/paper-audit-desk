import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3514s10

open scoped BigOperators

def claim_1 : Prop :=
  ∀ η : ℝ, 0 < η → let δ := η / (2+η); 0 < δ ∧ δ < 1

end Audit.A3514s10
