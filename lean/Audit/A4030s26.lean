import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4030s26

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ p a k : ℕ, Nat.Prime p → 0 < a → 0 < k →
    (Finset.sum (Finset.range (k + 1)) (fun j => -(-1 : ℤ) ^ (j / p) * (Nat.choose a (j / p) : ℤ))
      = -(p : ℤ) * (-1 : ℤ) ^ (k / p) * (Nat.choose (a - 1) (k / p) : ℤ)
        + ((p : ℤ) - 1 - (k % p : ℤ)) * (-1 : ℤ) ^ (k / p) * (Nat.choose a (k / p) : ℤ)
    ∧ Finset.sum (Finset.range (k + 1)) (fun j => -(-1 : ℤ) ^ (j / p) * (Nat.choose a (j / p) : ℤ))
      ≤ (p : ℤ) * (Nat.choose a (k / p) : ℤ))

end Audit.A4030s26
