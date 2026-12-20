import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3330s9

open scoped BigOperators

def claim_1 : Prop :=
  ∀ (k : ℕ) (q : ℝ), (∑ j ∈ Finset.range (k+1), q^j*(1-q)^(k-j)*(k.choose j : ℝ)) = 1

end Audit.A3330s9
