import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3816s86

open scoped BigOperators

def claim_1 : Prop :=
  ∀ (R : Type) [CommSemiring R] (n : ℕ) (x y : R),
    (∑ k ∈ Finset.range (n+1), (n.choose k : R)*x^(n-k)*y^k) = (x+y)^n

end Audit.A3816s86
