import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A1988s1

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ r : ℕ, 0 < r → 2 * r = 2 * (r + 1)

end Audit.A1988s1
