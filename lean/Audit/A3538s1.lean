import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3538s1

def reverseDecimal (n : ℕ) : ℕ :=
  (n.digits 10).reverse.foldl (fun acc d => 10 * acc + d) 0

def vValue (n : ℕ) : ℤ :=
  n.factorization.support.sum (fun p =>
    (p : ℤ) + if n.factorization p = 1 then 0 else (n.factorization p : ℤ))

def IsPrimeVPalindrome (n : ℕ) : Prop :=
  Prime n ∧ ¬ 10 ∣ n ∧ n ≠ reverseDecimal n ∧ vValue n = vValue (reverseDecimal n)

def claim_1 : Prop :=
  ∀ n : ℕ, IsPrimeVPalindrome n ↔
    ∃ m : ℕ, 4 ≤ m ∧ n = 5 * 10 ^ m - 1 ∧ Prime (5 * 10 ^ m - 3)

end Audit.A3538s1
