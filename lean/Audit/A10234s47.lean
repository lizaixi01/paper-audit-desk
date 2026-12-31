import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10234s47

def claim_1 : Prop :=
  ∀ n : ℕ, 0 < n →
    Nat.floor ((200 : ℝ) + (5000 : ℝ) / (n : ℝ)) = 200 + 5000 / n

end Audit.A10234s47
