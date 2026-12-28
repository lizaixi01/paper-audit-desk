import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3006s11

def claim_1 : Prop :=
  ∀ (k n : ℕ), 5 ≤ 2 * k + 1 → 2 * k + 1 ≤ n →
    (((n : ℚ) - 1) ^ 2 / 4 + 1) < ((n ^ 2 / 4 : ℕ) : ℚ)

end Audit.A3006s11
