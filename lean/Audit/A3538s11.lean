import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3538s11

def iota (α : ℕ) : ℕ :=
  if α > 1 then α else 0

def vFun (n : ℕ) : ℕ :=
  Finsupp.sum n.factorization (fun p α => p + iota α)

def decLen (n : ℕ) : ℕ :=
  (Nat.digits 10 n).length

def rev10 (n : ℕ) : ℕ :=
  Nat.ofDigits 10 (Nat.digits 10 n).reverse

def isVPalindrome (n : ℕ) : Prop :=
  n ≥ 1 ∧ ¬ (10 ∣ n) ∧ n ≠ rev10 n ∧ vFun n = vFun (rev10 n)

def claim_1 : Prop :=
  ∀ (m p f q β : ℕ),
    m ≥ 4 →
    Nat.Prime p →
    isVPalindrome p →
    decLen p = m + 1 →
    rev10 p = f * q ^ β →
    Nat.Prime q →
    (∀ r : ℕ, Nat.Prime r → r ∣ rev10 p → r ≤ q) →
    β ≥ 1 →
    q ^ β ∣ rev10 p →
    ¬ (q ^ (β + 1) ∣ rev10 p) →
    (vFun f = p - vFun (q ^ β) ∧ p - vFun (q ^ β) = p - q - iota β) ∧
      decLen (vFun f) = decLen (p - q - iota β) ∧
      decLen (vFun f) ≥ decLen (p - q - β)

end Audit.A3538s11
