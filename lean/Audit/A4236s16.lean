import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4236s16

def claim_1 : Prop :=
  ∀ (F1 F2 F3 x0 : ℝ), F3 ≠ 0 → 0 < F2 ^ 2 - F1 * F3 →
    (F3 / 2) * ((F3 * x0 - F2 + Real.sqrt (F2 ^ 2 - F1 * F3)) / F3) ^ 2 +
      (F2 - F3 * x0) * ((F3 * x0 - F2 + Real.sqrt (F2 ^ 2 - F1 * F3)) / F3) +
      (F3 / 2 * x0 ^ 2 - F2 * x0 + F1) = 0

end Audit.A4236s16
