import Mathlib

set_option autoImplicit false

namespace Audit.A2541s9

def IsPythagoreanTriple (a b c : ℕ) : Prop :=
  1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ a ^ 2 + b ^ 2 = c ^ 2

def SatisfiesPythagoreanEncoding (n : ℕ) (x : ℕ → Bool) : Prop :=
  ∀ a b c : ℕ, IsPythagoreanTriple a b c → c ≤ n →
    (x a = true ∨ x b = true ∨ x c = true) ∧
    (x a = false ∨ x b = false ∨ x c = false)

def flippedAssignment (x : ℕ → Bool) : ℕ → Bool :=
  fun k => !(x k)

def claim_1 : Prop :=
  ∀ (n i : ℕ), 1 ≤ i → i ≤ n →
    (∀ x : ℕ → Bool,
      SatisfiesPythagoreanEncoding n x ↔
        SatisfiesPythagoreanEncoding n (flippedAssignment x)) ∧
    ((∃ x : ℕ → Bool, SatisfiesPythagoreanEncoding n x) ↔
      (∃ x : ℕ → Bool, SatisfiesPythagoreanEncoding n x ∧ x i = true)) ∧
    (∀ x : ℕ → Bool, SatisfiesPythagoreanEncoding n x →
      (x i = true ∧
        SatisfiesPythagoreanEncoding n (flippedAssignment x) ∧
        (flippedAssignment x) i = false) ∨
      (x i = false ∧
        SatisfiesPythagoreanEncoding n (flippedAssignment x) ∧
        (flippedAssignment x) i = true))

end Audit.A2541s9
