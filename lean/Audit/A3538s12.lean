import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3538s12

def iotaNat (a : ℕ) : ℤ :=
  if 1 < a then (a : ℤ) else 0

def vFun (n : ℕ) : ℤ :=
  ∑ p ∈ n.primeFactors, ((p : ℤ) + iotaNat (n.factorization p))

def rev10 (n : ℕ) : ℕ :=
  ((Nat.digits 10 n).reverse).foldl (fun acc d => acc * 10 + d) 0

def length10 (n : ℕ) : ℕ :=
  (Nat.digits 10 n).length

def isVP10 (n : ℕ) : Prop :=
  1 ≤ n ∧ ¬ (10 ∣ n) ∧ n ≠ rev10 n ∧ vFun n = vFun (rev10 n)

def claim_1 : Prop :=
  ∀ (m p f q β : ℕ),
    4 ≤ m →
    Nat.Prime p →
    isVP10 p →
    length10 p = m + 1 →
    10 ^ m + 3 ≤ p →
    p ≤ 10 ^ (m + 1) - 3 →
    rev10 p > p →
    ¬ Nat.Prime (rev10 p) →
    Nat.Prime q →
    1 ≤ β →
    q ∣ rev10 p →
    (∀ r : ℕ, Nat.Prime r → r ∣ rev10 p → r ≤ q) →
    q ^ β ∣ rev10 p →
    ¬ (q ^ (β + 1) ∣ rev10 p) →
    rev10 p = f * q ^ β →
    ((β : ℝ) ≤ Real.logb 2 ((10 : ℝ) ^ (m + 1) - 1) ∧
      Real.logb 2 ((10 : ℝ) ^ (m + 1) - 1) < (10 : ℝ) ^ (m - 1))

end Audit.A3538s12
