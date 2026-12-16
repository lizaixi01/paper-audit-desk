import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3538s11

def iotaFun (α : ℕ) : ℤ :=
  if 1 < α then (α : ℤ) else 0

def vFun (n : ℕ) : ℤ :=
  ∑ p ∈ n.primeFactors, ((p : ℤ) + iotaFun (n.factorization p))

def rev10 (n : ℕ) : ℕ :=
  Nat.ofDigits 10 (Nat.digits 10 n).reverse

def lenZ (a : ℤ) : ℤ :=
  ((Nat.digits 10 a.toNat).length : ℤ)

def isVPali (n : ℕ) : Prop :=
  ¬ (10 ∣ n) ∧ n ≠ rev10 n ∧ vFun n = vFun (rev10 n)

def claim_1 : Prop :=
  ∀ (m p f q β l : ℕ),
    4 ≤ m →
    Nat.Prime p →
    isVPali p →
    lenZ (p : ℤ) = (m : ℤ) + 1 →
    (p : ℤ) = vFun p →
    (p : ℤ) = vFun (rev10 p) →
    p < rev10 p →
    ¬ Nat.Prime (rev10 p) →
    1 ≤ f →
    1 ≤ β →
    Nat.Prime q →
    q ∣ rev10 p →
    (∀ q' : ℕ, Nat.Prime q' → q' ∣ rev10 p → q' ≤ q) →
    q ^ β ∣ rev10 p →
    ¬ q ^ (β + 1) ∣ rev10 p →
    rev10 p = f * q ^ β →
    lenZ (q : ℤ) = (l : ℤ) →
    (vFun f = (p : ℤ) - vFun (q ^ β) ∧
      vFun f = (p : ℤ) - (q : ℤ) - iotaFun β) ∧
    lenZ (vFun f) = lenZ ((p : ℤ) - (q : ℤ) - iotaFun β) ∧
    lenZ (vFun f) ≥ lenZ ((p : ℤ) - (q : ℤ) - (β : ℤ))

end Audit.A3538s11
