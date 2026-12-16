import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3538s14

def L (n : ℕ) : ℤ :=
  if n = 0 then 0 else (Nat.log 10 n + 1 : ℤ)

def iota (α : ℕ) : ℕ :=
  if α > 1 then α else 0

def v (n : ℕ) : ℤ :=
  n.factorization.sum (fun p α => (p : ℤ) + (iota α : ℤ))

def r (n : ℕ) : ℕ :=
  (Nat.digits 10 n).foldl (fun acc d => acc * 10 + d) 0

def bracket (n m : ℕ) : ℤ :=
  if n < m then 1 else 0

def IsVPalindrome (n : ℕ) : Prop :=
  1 ≤ n ∧ ¬(10 ∣ n) ∧ n ≠ r n ∧ v n = v (r n)

def ExactDiv (q β a : ℕ) : Prop :=
  q ^ β ∣ a ∧ ¬(q ^ (β + 1) ∣ a)

def IsLargestPrimeFactor (q a : ℕ) : Prop :=
  Nat.Prime q ∧ ∀ q', Nat.Prime q' → q' ∣ a → q' ≤ q

def claim_1 : Prop :=
  ∀ (m p f q β ℓ : ℕ),
    4 ≤ m →
    Nat.Prime p →
    IsVPalindrome p →
    L p = ((m : ℤ) + 1) →
    r p = f * q ^ β →
    IsLargestPrimeFactor q (r p) →
    ExactDiv q β (r p) →
    L q = (ℓ : ℤ) →
    1 < r p ∧ ¬Nat.Prime (r p) →
    r p > p ∧
    (L f = ((m : ℤ) + 1 - L (q ^ β) + bracket (r p) (10 ^ ((L f + L (q ^ β) - 1).toNat)))) ∧
    (L (q ^ β) = ((m : ℤ) + 1 - L f + bracket (r p) (10 ^ ((L f + L (q ^ β) - 1).toNat)))) ∧
    (L (q ^ β) ≥ (ℓ : ℤ)) ∧
    (L f ≤ ((m : ℤ) + 1)) ∧
    (L f ≤ ((m : ℤ) + 2 - (ℓ : ℤ))) ∧
    (L f ≤ ((m : ℤ) + 1 - (β : ℤ) * ((ℓ : ℤ) - 1))) ∧
    (L (p - q - β) ≤ ((m : ℤ) + 2 - (ℓ : ℤ)))

end Audit.A3538s14
