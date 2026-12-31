import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10903s52

def claim_1 : Prop :=
  ∀ (α a b : ℝ), 1 ≤ α →
    2 * a * b ≤ α * (a / α + b) ^ 2 ∧
    2 * a * b ≤ Real.sqrt α * (a ^ 2 / α + b ^ 2)

end Audit.A10903s52
