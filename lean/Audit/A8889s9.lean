import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8889s9

def claim_1 : Prop :=
  ∀ (a b : ℕ) (α : ℝ),
    (1 / 2 : ℝ) < α → α < 1 → b + 2 ≤ a →
      let least (x y : ℕ) : ℝ :=
        ((α * (x + y : ℕ) -
            Real.sqrt (α ^ 2 * (x + y : ℕ) ^ 2 +
              4 * (x : ℝ) * (y : ℝ) * (1 - 2 * α))) / 2)
      least a b < least (a - 1) (b + 1)

end Audit.A8889s9
