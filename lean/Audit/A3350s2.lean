import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3350s2

def claim_1 : Prop :=
  ∀ x y z : ℝ, 1 ≤ x → x < y → y < z →
    (1 / Real.sqrt x - 1 / Real.sqrt z) ^ 2 >
      (1 / Real.sqrt x - 1 / Real.sqrt y) ^ 2 +
      (1 / Real.sqrt y - 1 / Real.sqrt z) ^ 2

end Audit.A3350s2
