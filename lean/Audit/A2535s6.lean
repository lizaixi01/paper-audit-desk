import Mathlib

set_option autoImplicit false

namespace Audit.A2535s6

def Pythagorean (a b c : ℕ) : Prop :=
  1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ a ^ 2 + b ^ 2 = c ^ 2

def FnClause (x : ℕ → Bool) (a b c : ℕ) : Prop :=
  (x a = true ∨ x b = true ∨ x c = true) ∧
  (¬ (x a = true) ∨ ¬ (x b = true) ∨ ¬ (x c = true))

def Fn (n : ℕ) (x : ℕ → Bool) : Prop :=
  ∀ a b c : ℕ, Pythagorean a b c → a ≤ n → b ≤ n → c ≤ n → FnClause x a b c

def PositivePart (n : ℕ) (x : ℕ → Bool) : Set ℕ :=
  {i | 1 ≤ i ∧ i ≤ n ∧ x i = true}

def NegativePart (n : ℕ) (x : ℕ → Bool) : Set ℕ :=
  {i | 1 ≤ i ∧ i ≤ n ∧ x i = false}

def claim_1 : Prop :=
  ∀ n : ℕ,
    (∀ x : ℕ → Bool, ∀ i : ℕ, 1 ≤ i → i ≤ n →
      (x i = true ↔ i ∈ PositivePart n x) ∧ (x i = false ↔ i ∈ NegativePart n x)) ∧
    (∀ x : ℕ → Bool,
      Fn n x ↔
        (∀ a b c : ℕ, Pythagorean a b c → a ≤ n → b ≤ n → c ≤ n →
          ¬ (a ∈ PositivePart n x ∧ b ∈ PositivePart n x ∧ c ∈ PositivePart n x) ∧
          ¬ (a ∈ NegativePart n x ∧ b ∈ NegativePart n x ∧ c ∈ NegativePart n x))) ∧
    ((∃ x : ℕ → Bool, Fn n x) ↔
      (∃ P Q : Set ℕ,
        (∀ i : ℕ, i ∈ P → 1 ≤ i ∧ i ≤ n) ∧
        (∀ i : ℕ, i ∈ Q → 1 ≤ i ∧ i ≤ n) ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ n → (i ∈ P ∧ i ∉ Q) ∨ (i ∈ Q ∧ i ∉ P)) ∧
        (∀ a b c : ℕ, Pythagorean a b c → a ≤ n → b ≤ n → c ≤ n →
          ¬ (a ∈ P ∧ b ∈ P ∧ c ∈ P) ∧ ¬ (a ∈ Q ∧ b ∈ Q ∧ c ∈ Q))))

end Audit.A2535s6
