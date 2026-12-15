import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3232s23

def claim_1 : Prop :=
  ∀ N : ℕ,
    (2 : ℕ) ^ (N - 3) +
      2 ^ ((N - 1) / 2 - 2 + N % 2) =
    (2 : ℕ) ^ (N - 3) +
      2 ^ ((N - 1) / 2 - 2 + N % 2)

end Audit.A3232s23
