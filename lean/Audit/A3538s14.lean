import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3538s14

def decimalLength (n : Nat) : Int := (Nat.digits 10 n).length

def decimalLengthInt (z : Int) : Int := decimalLength z.toNat

def decimalReverse (n : Nat) : Nat :=
  (Nat.digits 10 n).reverse.foldl (fun acc d => 10 * acc + d) 0

def iota (a : Nat) : Nat := if a = 1 then 0 else a

def v (n : Nat) : Int :=
  n.factorization.sum fun p a =>
    if a = 1 then (p : Int) else (p : Int) + (a : Int)

def IsVPalindrome (n : Nat) : Prop :=
  1 ≤ n ∧ 2 ≤ 10 ∧ ¬ 10 ∣ n ∧ n ≠ decimalReverse n ∧ v n = v (decimalReverse n)

def iverson (P : Prop) [Decidable P] : Int := if P then 1 else 0

def claim_1 : Prop :=
  ∀ (m p f q β ℓ : Nat),
    4 ≤ m →
    Nat.Prime p →
    IsVPalindrome p →
    decimalLength p = (m : Int) + 1 →
    decimalReverse p > p →
    ¬ Nat.Prime (decimalReverse p) →
    decimalReverse p = f * q ^ β →
    Nat.Prime q →
    1 ≤ β →
    q ^ β ∣ decimalReverse p →
    ¬ q ^ (β + 1) ∣ decimalReverse p →
    (∀ r : Nat, Nat.Prime r → r ∣ decimalReverse p → r ≤ q) →
    decimalLength q = (ℓ : Int) →
    (decimalLength f = (m : Int) + 1 - decimalLength (q ^ β) +
      iverson ((decimalReverse p : Int) < (10 : Int) ^ (decimalLength f + decimalLength (q ^ β) - 1).toNat)) ∧
    (decimalLength (q ^ β) = (m : Int) + 1 - decimalLength f +
      iverson ((decimalReverse p : Int) < (10 : Int) ^ (decimalLength f + decimalLength (q ^ β) - 1).toNat)) ∧
    (decimalLength (q ^ β) ≥ (ℓ : Int)) ∧
    (decimalLength f ≤ (m : Int) + 1) ∧
    (decimalLength f ≤ (m : Int) + 2 - (ℓ : Int)) ∧
    (decimalLength f ≤ (m : Int) + 1 - (β : Int) * ((ℓ : Int) - 1)) ∧
    (decimalLengthInt ((p : Int) - (q : Int) - (β : Int)) ≤ (m : Int) + 2 - (ℓ : Int))

end Audit.A3538s14
