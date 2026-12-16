import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3489s26

def boundaryClasses (N m : ℤ) : ℚ :=
  (2 : ℚ) ^ (2 * m - 3) + (2 : ℚ) ^ (m - 2 + (N % 2))

def claim_1 : Prop :=
  ∀ N m : ℤ, boundaryClasses N m =
    (2 : ℚ) ^ (2 * m - 3) + (2 : ℚ) ^ (m - 2 + (N % 2))

end Audit.A3489s26
