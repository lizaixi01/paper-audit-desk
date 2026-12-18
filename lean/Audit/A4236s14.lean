import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4236s14

def claim_1 : Prop :=
  ∀ (F1 F2 F3 x0 : ℝ), F3 ≠ 0 → 0 < F2 ^ 2 - F1 * F3 →
    ∃ x y : ℝ, x ≠ y ∧
      (F3 / 2) * x ^ 2 + (F2 - F3 * x0) * x + (F3 / 2 * x0 ^ 2 - F2 * x0 + F1) = 0 ∧
      (F3 / 2) * y ^ 2 + (F2 - F3 * x0) * y + (F3 / 2 * x0 ^ 2 - F2 * x0 + F1) = 0

end Audit.A4236s14
