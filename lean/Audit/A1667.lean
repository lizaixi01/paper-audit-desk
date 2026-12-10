import Mathlib

set_option autoImplicit false

namespace Audit.A1667

/-- Theorem main -/
def claim_1 : Prop :=
  ∀ n : ℕ, Odd n → 1 < n →
    ∃ l : List ℕ, l.length ≤ 5 ∧ (∀ p ∈ l, Nat.Prime p) ∧ l.sum = n

/-- Theorem gh-check -/
def claim_2 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n ≤ 400000000000000 → Even n →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n

/-- Theorem Ramare-Saouter -/
def claim_3 : Prop :=
  ∀ x : ℝ, (11 / 10 : ℝ) * 10 ^ 10 ≤ x →
    ∃ p : ℕ, Nat.Prime p ∧ (p : ℝ) ≤ x ∧
      x - (p : ℝ) ≤ x / ((28 / 10 : ℝ) * 10 ^ 7)

/-- Section 6 first bullet -/
def claim_4 : Prop :=
  ∀ n : ℕ, 3 ≤ n → n ≤ 28000000 * 400000000000000 → Odd n →
    ∃ l : List ℕ, l.length ≤ 3 ∧ (∀ p ∈ l, Nat.Prime p) ∧ l.sum = n

/-- Section 6 second bullet -/
def claim_5 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 28000000 ^ 2 * 400000000000000 → Even n →
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, Nat.Prime p) ∧ l.sum = n

/-- Section 6 third bullet -/
def claim_6 : Prop :=
  ∀ n : ℕ, 3 ≤ n → n ≤ 28000000 ^ 3 * 400000000000000 → Odd n →
    ∃ l : List ℕ, l.length ≤ 5 ∧ (∀ p ∈ l, Nat.Prime p) ∧ l.sum = n

/-- Theorem mod -/
def claim_7 : Prop :=
  ∀ x : ℤ, (87 : ℤ) * 10 ^ 35 ≤ x → (x : ℝ) ≤ Real.exp (3100 : ℝ) →
    ∃ n : ℤ, x - 400000000000000 ≤ n ∧ n ≤ x - 2 ∧
      ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧
        Odd p ∧ Odd q ∧ Odd r ∧ (p : ℤ) + (q : ℤ) + (r : ℤ) = n

end Audit.A1667
