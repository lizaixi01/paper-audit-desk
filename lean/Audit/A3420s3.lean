import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3420s3

open scoped BigOperators

def sumFour (n : ℕ) : ℕ :=
  ∑ a ∈ Finset.range (n+1), ∑ b ∈ Finset.range (n+1),
  ∑ c ∈ Finset.range (n+1), ∑ d ∈ Finset.range (n+1),
    if a+b+c+d=n then (n.factorial/(a.factorial*b.factorial*c.factorial*d.factorial))^2 else 0
def claim_1 : Prop :=
  ∀ n : ℕ, sumFour n =
    ∑ j ∈ Finset.range (n+1), (n.choose j)^2*(2*j).choose j*(2*n-2*j).choose (n-j)

end Audit.A3420s3
