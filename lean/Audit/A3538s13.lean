import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3538s13

def iotaFun (alpha : Nat) : Int :=
  if alpha = 1 then 0 else Int.ofNat alpha

def vFun (n : Nat) : Int :=
  Finset.sum n.factorization.support (fun p => Int.ofNat p + iotaFun (n.factorization p))

def lengthNat (n : Nat) : Nat :=
  (Nat.digits 10 n).length

def lengthInt (n : Int) : Nat :=
  lengthNat n.toNat

def reverseNat (n : Nat) : Nat :=
  (Nat.digits 10 n).foldl (fun acc d => acc * 10 + d) 0

def isVPalindrome10 (n : Nat) : Prop :=
  ¬ 10 ∣ n ∧ n ≠ reverseNat n ∧ vFun n = vFun (reverseNat n)

def claim_1 : Prop :=
  ∀ p m f q beta ell : Nat,
    Nat.Prime p ∧
    isVPalindrome10 p ∧
    m ≥ 4 ∧
    lengthNat p = m + 1 ∧
    reverseNat p > p ∧
    ¬ Nat.Prime (reverseNat p) ∧
    f ≥ 1 ∧
    reverseNat p = f * q ^ beta ∧
    Nat.Prime q ∧
    beta ≥ 1 ∧
    (∀ x : Nat, Nat.Prime x → x ∣ reverseNat p → x ≤ q) →
    ¬ q ^ (beta + 1) ∣ reverseNat p →
    ell = lengthNat q →
    ell ≤ m - 1 →
    lengthInt (Int.ofNat p - Int.ofNat q - Int.ofNat beta) ≥ m ∧
      lengthInt (Int.ofNat p - Int.ofNat q - iotaFun beta) ≥ m ∧
      lengthInt (vFun f) ≥ m

end Audit.A3538s13
