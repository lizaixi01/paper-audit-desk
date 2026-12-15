import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2992s18

def IsPrimePower (q : ℕ) : Prop := ∃ p m : ℕ, p.Prime ∧ 0 < m ∧ q = p ^ m

def ClassicalMDS (q n k d : ℕ) : Prop :=
  k ≤ n ∧ d = n - k + 1

def EAQECCMDS (q n k d : ℕ) (c : ℤ) : Prop :=
  k ≤ n ∧ 0 ≤ c ∧ c ≤ (n : ℤ) - 1 ∧
  (n : ℤ) + c - (k : ℤ) = 2 * ((d : ℤ) - 1)

def HermitianHullDimension (q n k : ℕ) (h : ℕ) : Prop :=
  ClassicalMDS (q ^ 2) n k (n - k + 1) ∧ h = k - 1

def claim_1 : Prop :=
  ∀ q : ℕ, IsPrimePower q → 2 < q →
    ∀ n : ℕ,
      n = (q - 1) * 1 ∨ n = (q - 1) * 1 + 1 ∨
      (∃ r : ℕ, 1 ≤ r ∧ r ≤ q + 1 ∧
        (n = (q - 1) * r ∨ n = (q - 1) * r + 1)) →
      Nat.Coprime n q →
      ∀ k : ℕ, 1 ≤ k → k < q - 1 →
        ∃ C : ℕ, HermitianHullDimension (q ^ 2) n k C →
          ClassicalMDS (q ^ 2) n (n - k) (k + 1) ∧
          EAQECCMDS q n 1 (n - k + 1) ((n : ℤ) - 2 * (k : ℤ) + 1) ∧
          EAQECCMDS q n (n - 2 * k + 1) (k + 1) 1

end Audit.A2992s18
