import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3254s14

def claim_1 : Prop :=
  ∀ (a b n : ℝ), 0 < a → 0 < b → 0 < n → a ≤ b → a * b ^ 2 ≤ n ^ 3 →
    a * b ≤ a ^ (3 / 4 : ℝ) * b ^ (1 / 2 : ℝ) * n ^ (3 / 4 : ℝ)

end Audit.A3254s14
