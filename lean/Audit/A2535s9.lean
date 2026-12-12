import Mathlib

set_option autoImplicit false

namespace Audit.A2535s9

def IsPythagoreanTriple (a b c : ℕ) : Prop :=
  a ^ 2 + b ^ 2 = c ^ 2

def SatisfiesPythagoreanEncoding (n : ℕ) (x : ℕ → Bool) : Prop :=
  ∀ a b c : ℕ,
    1 ≤ a → a ≤ n → 1 ≤ b → b ≤ n → 1 ≤ c → c ≤ n →
    IsPythagoreanTriple a b c →
    (x a = true ∨ x b = true ∨ x c = true) ∧
    (x a = false ∨ x b = false ∨ x c = false)

def ComplementAssignment (x : ℕ → Bool) : ℕ → Bool :=
  fun i => !(x i)

def claim_1 : Prop :=
  ∀ n : ℕ,
    (∀ x : ℕ → Bool,
      SatisfiesPythagoreanEncoding n x →
      SatisfiesPythagoreanEncoding n (ComplementAssignment x)) ∧
    ∀ i : ℕ, 1 ≤ i → i ≤ n →
      (((∃ x : ℕ → Bool,
          SatisfiesPythagoreanEncoding n x ∧ x i = true) ↔
        (∃ x : ℕ → Bool, SatisfiesPythagoreanEncoding n x)) ∧
      ∀ x : ℕ → Bool, SatisfiesPythagoreanEncoding n x →
        x i = true ∨
          (SatisfiesPythagoreanEncoding n (ComplementAssignment x) ∧
            (ComplementAssignment x) i = true))

end Audit.A2535s9
