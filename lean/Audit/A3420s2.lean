import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3420s2

open scoped BigOperators

def claim_1 : Prop :=
  ∀ n : ℕ, (2*n).choose n *
    (∑ j ∈ Finset.range (n+1), ∑ k ∈ Finset.range (n+1),
      if j+k=n then (n.factorial/(j.factorial*k.factorial))^2 else 0) =
      ((2*n).choose n)^2

end Audit.A3420s2
