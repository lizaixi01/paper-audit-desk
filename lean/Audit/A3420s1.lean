import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3420s1

open scoped BigOperators

def sumThree (n : ℕ) : ℕ :=
  ∑ a ∈ Finset.range (n+1), ∑ b ∈ Finset.range (n+1), ∑ c ∈ Finset.range (n+1),
    if a+b+c = n then (n.factorial/(a.factorial*b.factorial*c.factorial))^2 else 0
def claim_1 : Prop :=
  ∀ n : ℕ, sumThree n = ∑ j ∈ Finset.range (n+1), (n.choose j)^2*(2*j).choose j

end Audit.A3420s1
