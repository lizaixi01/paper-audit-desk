import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3489s26

def claim_1 : Prop :=
  ∀ (m N : ℕ),
    (2 : ℝ) ^ (2 * (m : ℤ) - 3) + (2 : ℝ) ^ ((m : ℤ) - 2 + (N % 2 : ℕ)) =
      (2 : ℝ) ^ (2 * (m : ℤ) - 3) + (2 : ℝ) ^ ((m : ℤ) - 2 + (N % 2 : ℕ))

end Audit.A3489s26
