import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3538s6

def claim_1 : Prop := ∀ (k : ℕ) (x : ℕ → ℝ), (∀ i, i < k → 2 ≤ x i) →
  ∑ i ∈ Finset.range k, x i ≤ ∏ i ∈ Finset.range k, x i

end Audit.A3538s6
