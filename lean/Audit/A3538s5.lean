import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3538s5

/-- Decimal length: number of digits of `n` in base 10, with `L 0 = 0` by convention. -/
def L (n : ℕ) : ℤ :=
  if n = 0 then 0 else (Nat.digits 10 n).length

def claim_1 : Prop :=
  ∀ (k : ℕ) (f : ℕ → ℕ), (∀ i, i < k → f i ≥ 1) →
    L (∏ i ∈ Finset.range k, f i) + (k : ℤ) ≥ (∑ i ∈ Finset.range k, L (f i)) + 1

end Audit.A3538s5
