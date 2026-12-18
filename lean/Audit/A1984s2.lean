import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A1984s2

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ n : ℕ, 9 ≤ n → 1 + 0 + 0 + 4 + 3 + 2 + 1 + 1 + (n - 9) = n + 2

end Audit.A1984s2
