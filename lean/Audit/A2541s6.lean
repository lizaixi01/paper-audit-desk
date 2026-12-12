import Mathlib

set_option autoImplicit false

namespace Audit.A2541s6

def InRange (n i : ℕ) : Prop :=
  1 ≤ i ∧ i ≤ n
def NotEqualConstraint (x : ℕ → Prop) (a b c : ℕ) : Prop :=
  (x a ∨ x b ∨ x c) ∧ (¬ x a ∨ ¬ x b ∨ ¬ x c)
def SatisfiesFn (n : ℕ) (x : ℕ → Prop) : Prop :=
  ∀ a b c : ℕ, InRange n a → InRange n b → InRange n c → a ^ 2 + b ^ 2 = c ^ 2 → NotEqualConstraint x a b c
def IsPartitionNoTriple (n : ℕ) (pos neg : Set ℕ) : Prop :=
  (∀ i : ℕ, i ∈ pos → InRange n i) ∧
  (∀ i : ℕ, i ∈ neg → InRange n i) ∧
  (∀ i : ℕ, InRange n i → (i ∈ pos ∧ i ∉ neg) ∨ (i ∉ pos ∧ i ∈ neg)) ∧
  (∀ a b c : ℕ, InRange n a → InRange n b → InRange n c → a ^ 2 + b ^ 2 = c ^ 2 → ¬ (a ∈ pos ∧ b ∈ pos ∧ c ∈ pos) ∧ ¬ (a ∈ neg ∧ b ∈ neg ∧ c ∈ neg))
def claim_1 : Prop :=
  ∀ n : ℕ,
    (∀ x : ℕ → Prop, SatisfiesFn n x ↔ IsPartitionNoTriple n {i | InRange n i ∧ x i} {i | InRange n i ∧ ¬ x i}) ∧
    ((∃ x : ℕ → Prop, SatisfiesFn n x) ↔ ∃ pos neg : Set ℕ, IsPartitionNoTriple n pos neg)

end Audit.A2541s6
