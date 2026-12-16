import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3538s10

def claim_1 : Prop := ∀ n : ℤ, 2 ≤ n → (n + 1) * Real.logb 2 10 < 10 ^ (n - 1 : ℤ)

end Audit.A3538s10
