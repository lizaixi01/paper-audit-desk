import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3004s22

def claim_1 : Prop :=
  ∀ x : ℚ, x ≠ 0 →
    ((x ^ (-1 : ℤ)) ^ 2 / (1 - 2 * (x ^ (-1 : ℤ)))) *
      (x ^ 2 / (1 - 2 * x)) *
      (((1 - (1 - (x ^ (-1 : ℤ))) * x) *
        (1 - (x ^ (-1 : ℤ)) * (1 - x)) *
        (1 - (1 - (x ^ (-1 : ℤ))) * (1 - x))) /
        (x + (x ^ (-1 : ℤ)) - 1)) = 1

end Audit.A3004s22
