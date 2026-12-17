import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4030s36

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ n k : ℕ,
    ∑ j ∈ Finset.range (k + 1), (j + n).choose n =
      (k + n + 1).choose (n + 1)

end Audit.A4030s36
