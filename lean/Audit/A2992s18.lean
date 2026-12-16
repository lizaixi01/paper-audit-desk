import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2992s18

def PrimePower (q : ℕ) : Prop :=
  ∃ p m : ℕ, Nat.Prime p ∧ q = p ^ m

structure MDSCode (q n : ℕ) where
  length : ℕ
  dimension : ℕ
  distance : ℕ
  hermitianHullDimension : ℤ

structure EAQECC (q : ℕ) where
  length : ℤ
  logicalDimension : ℤ
  distance : ℤ
  entanglement : ℤ
  baseField : ℕ

def claim_1 : Prop :=
  ∀ q : ℕ, 2 < q → PrimePower q →
    ∀ n : ℕ,
      (∃ r : ℕ,
        1 ≤ r ∧ r ≤ q + 1 ∧ Nat.gcd n q = 1 ∧
        (n = (q - 1) * r ∨ n = (q - 1) * r + 1)) →
      ∀ k : ℕ, 1 ≤ k → k < q - 1 →
        ∃ C1 C2 : MDSCode q n,
          C1.length = n ∧
          C1.dimension = k ∧
          C1.distance = n - k + 1 ∧
          C2.length = n ∧
          C2.dimension = n - k ∧
          C2.distance = k + 1 ∧
          C1.hermitianHullDimension = (k : ℤ) - 1 ∧
          (∃ e1 : EAQECC q,
            e1.length = (n : ℤ) ∧
            e1.logicalDimension = 1 ∧
            e1.distance = (n : ℤ) - (k : ℤ) + 1 ∧
            e1.entanglement = (n : ℤ) - 2 * (k : ℤ) + 1 ∧
            e1.baseField = q) ∧
          (∃ e2 : EAQECC q,
            e2.length = (n : ℤ) ∧
            e2.logicalDimension = (n : ℤ) - 2 * (k : ℤ) + 1 ∧
            e2.distance = (k : ℤ) + 1 ∧
            e2.entanglement = 1 ∧
            e2.baseField = q)

end Audit.A2992s18
