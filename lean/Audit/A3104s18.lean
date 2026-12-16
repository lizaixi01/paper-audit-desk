import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3104s18

def PrimePower (q : Nat) : Prop :=
  ∃ p : Nat, Nat.Prime p ∧ ∃ e : Nat, 0 < e ∧ q = p ^ e

def IsMDSCode (n k d : Nat) : Prop :=
  (d : Int) = (n : Int) - (k : Int) + 1

def IsMDSEAQECC (n k d c : Nat) : Prop :=
  (n : Int) + (c : Int) - (k : Int) = 2 * ((d : Int) - 1)

structure HermitianCodeData (base n k d : Nat) where
  dimension : Nat
  minimumDistance : Nat
  hullDimension : Nat
  dualDimension : Nat
  dualMinimumDistance : Nat
  dualHullDimension : Nat

structure EAQECCData (q n k d c : Nat) where
  logicalDimension : Nat
  minimumDistance : Nat
  sharedStates : Nat

def claim_1 : Prop :=
  ∀ q n k : Nat,
    PrimePower q →
    q > 2 →
    (∃ r : Nat, 1 ≤ r ∧ r ≤ q + 1 ∧ Nat.gcd n q = 1 ∧
      (n = (q - 1) * r ∨ n = (q - 1) * r + 1)) →
    1 ≤ k ∧ k < q - 1 →
    ∃ C₁ : HermitianCodeData (q * q) n k (n - k + 1),
      ∃ C₂ : HermitianCodeData (q * q) n (n - k) (k + 1),
        C₁.dimension = k ∧
        C₁.minimumDistance = n - k + 1 ∧
        (C₁.hullDimension : Int) = (k : Int) - 1 ∧
        C₁.dualDimension = n - k ∧
        C₁.dualMinimumDistance = k + 1 ∧
        (C₁.dualHullDimension : Int) = (k : Int) - 1 ∧
        C₂.dimension = n - k ∧
        C₂.minimumDistance = k + 1 ∧
        (C₂.hullDimension : Int) = (k : Int) - 1 ∧
        C₂.dualDimension = k ∧
        C₂.dualMinimumDistance = n - k + 1 ∧
        (C₂.dualHullDimension : Int) = (k : Int) - 1 ∧
        IsMDSCode n k (n - k + 1) ∧
        IsMDSCode n (n - k) (k + 1) ∧
        (∃ E₁ : EAQECCData q n 1 (n - k + 1) (n - 2 * k + 1),
          E₁.logicalDimension = 1 ∧
          E₁.minimumDistance = n - k + 1 ∧
          E₁.sharedStates = n - 2 * k + 1 ∧
          IsMDSEAQECC n 1 (n - k + 1) (n - 2 * k + 1)) ∧
        (∃ E₂ : EAQECCData q n (n - 2 * k + 1) (k + 1) 1,
          (E₂.logicalDimension : Int) = (n : Int) - 2 * (k : Int) + 1 ∧
          E₂.minimumDistance = k + 1 ∧
          E₂.sharedStates = 1 ∧
          IsMDSEAQECC n (n - 2 * k + 1) (k + 1) 1)

end Audit.A3104s18
