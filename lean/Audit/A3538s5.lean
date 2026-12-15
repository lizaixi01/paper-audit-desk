import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3538s5

def L (n : ℕ) : ℕ := (Nat.digits 10 n).length

def claim_1 : Prop :=
  ∀ (k : ℕ) (n : ℕ → ℕ), 0 < k → (∀ i, 1 ≤ n i) →
    (∑ i ∈ Finset.range k, L (n i)) ≤ L (∏ i ∈ Finset.range k, n i) + (k - 1)

end Audit.A3538s5
