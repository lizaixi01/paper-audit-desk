import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2706s18

def claim_1 : Prop :=
  ∀ n k : ℕ, 2 ≤ k →
    (((2 : ℚ) ^ (n - 1) - 1) /
      (((2 : ℚ) ^ k - 1) * ((2 : ℚ) ^ (k - 1) - 1))) *
      (((2 : ℚ) ^ k - 1) * ((2 : ℚ) ^ k - 2)) =
      (2 : ℚ) ^ n - 2

end Audit.A2706s18
