import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2498s18

def lloyd3 (m k i : ℕ) : ℤ :=
  ∑ t ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (t + 1),
    ((-1 : ℤ) ^ j) * ((2 : ℤ) ^ (t - j)) * (Nat.choose i j : ℤ) * (Nat.choose (m - i) (t - j) : ℤ)

def claim_1 : Prop :=
  ∀ (m k i : ℕ), 5 ≤ m → 2 ≤ k → k ≤ (m - 1) / 2 → 1 ≤ i → i ≤ m →
    (∑ j ∈ Finset.Icc 1 k, (2 : ℤ) ^ j * (Nat.choose m j : ℤ)) ≠ -2 * (lloyd3 m k i - 1)

end Audit.A2498s18
