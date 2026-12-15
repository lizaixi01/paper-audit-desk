import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3538s12

def reverseDecimal (n : ℕ) : ℕ :=
  Nat.ofDigits 10 (List.reverse (Nat.digits 10 n))

def vValue (n : ℕ) : ℕ :=
  ∑ p ∈ n.factorization.support,
    if n.factorization p = 1 then p else p + n.factorization p

def IsVPalindrome (n : ℕ) : Prop :=
  ¬ 10 ∣ n ∧ n ≠ reverseDecimal n ∧ vValue n = vValue (reverseDecimal n)

def claim_1 : Prop :=
  ∀ (p m q f β : ℕ),
    4 ≤ m →
    Nat.Prime p →
    IsVPalindrome p →
    10 ^ m ≤ p ∧ p < 10 ^ (m + 1) →
    ¬ Nat.Prime (reverseDecimal p) →
    Nat.Prime q →
    reverseDecimal p = f * q ^ β →
    (∀ d : ℕ, Nat.Prime d → d ∣ reverseDecimal p → d ≤ q) →
    ¬ q ^ (β + 1) ∣ reverseDecimal p →
    (β : ℝ) ≤ Real.log (10 ^ (m + 1) - 1) / Real.log 2 ∧
    Real.log (10 ^ (m + 1) - 1) / Real.log 2 < (10 : ℝ) ^ (m - 1)

end Audit.A3538s12
