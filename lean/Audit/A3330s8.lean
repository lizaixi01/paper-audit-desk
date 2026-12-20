import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3330s8

open scoped BigOperators

def claim_1 : Prop :=
  ∀ (k : ℕ) (q : ℝ), (∑ j ∈ Finset.range (k+1), (j:ℝ)*((k.choose j : ℝ)*q^j*(1-q)^(k-j))) = q*k

end Audit.A3330s8
