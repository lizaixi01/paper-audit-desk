import Mathlib

set_option autoImplicit false

namespace Audit.A2541s3

def ContainsPythagoreanTriple (S : Finset ℕ) : Prop :=
  ∃ a b c : ℕ, a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ a ^ 2 + b ^ 2 = c ^ 2

def AllPartitionsContainPythagoreanTriple (n : ℕ) : Prop :=
  ∀ A B : Finset ℕ, A ∪ B = Finset.Icc 1 n → Disjoint A B →
    ContainsPythagoreanTriple A ∨ ContainsPythagoreanTriple B

def claim_1 : Prop :=
  ∀ n : ℕ, n > 2 → AllPartitionsContainPythagoreanTriple n →
    ∀ m : ℕ, m ≥ n → AllPartitionsContainPythagoreanTriple m

end Audit.A2541s3
