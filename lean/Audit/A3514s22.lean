import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3514s22

open scoped BigOperators

def claim_1 : Prop :=
  ∀ (m : ℕ) (α : ℝ), ∑ k ∈ Finset.range (m+1), α^k*(1-α)^(m-k)*(m.choose k : ℝ) = 1

end Audit.A3514s22
