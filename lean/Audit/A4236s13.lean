import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4236s13

def claim_1 : Prop :=
  ∀ (a b c h : ℝ), c ≠ 0 →
    (b - c * h) ^ 2 - 4 * (c / 2) * ((c / 2) * h ^ 2 - b * h + a) = b ^ 2 - a * c

end Audit.A4236s13
