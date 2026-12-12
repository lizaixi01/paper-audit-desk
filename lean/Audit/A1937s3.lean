import Mathlib

set_option autoImplicit false

namespace Audit.A1937s3

def notSeparated (a : ℕ) : Prop :=
  ∃ k : ℤ, (a : ℚ) ^ k ≠ 1

def littleOCondition (a : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, ∀ i : ℕ, N ≤ i →
      (i : ℝ) ≤ ε * ((max (a ^ i) (a ^ i + i) : ℕ) : ℝ)

def claim_1 : Prop :=
  ∀ a : ℕ, 0 < a →
    notSeparated a ∧
    (∀ i : ℕ, 0 < i →
      ((a ^ i) * a ^ (a ^ i) = a ^ (a ^ i + i)) ∧
      (|(a : ℤ) ^ i - ((a ^ i + i : ℕ) : ℤ)| = (i : ℤ))) ∧
    littleOCondition a

end Audit.A1937s3
