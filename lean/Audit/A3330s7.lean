import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3330s7

open scoped BigOperators

def claim_1 : Prop :=
  ∀ (k b : ℕ) (q : ℝ), 0 ≤ q → q ≤ 1 → (∑ j ∈ Finset.range (k+1), (k.choose j : ℝ)*q^j*(1-q)^(k-j)*min (j:ℝ) (b:ℝ)) ≤ min (q*k) (b:ℝ)

end Audit.A3330s7
