import Mathlib

set_option autoImplicit false

namespace Audit.A2535s3

def IsPythagoreanTriple (a b c : ℕ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧ a ^ 2 + b ^ 2 = c ^ 2

def ContainsPythagoreanTriple (s : Finset ℕ) : Prop :=
  ∃ a ∈ s, ∃ b ∈ s, ∃ c ∈ s, IsPythagoreanTriple a b c

def IsPartitionIntoTwoParts (n : ℕ) (part1 part2 : Finset ℕ) : Prop :=
  part1 ∪ part2 = Finset.Icc 1 n ∧ Disjoint part1 part2

def AllPartitionsContainPythagoreanTriple (n : ℕ) : Prop :=
  ∀ part1 part2 : Finset ℕ,
    IsPartitionIntoTwoParts n part1 part2 →
    ContainsPythagoreanTriple part1 ∨ ContainsPythagoreanTriple part2

def claim_1 : Prop :=
  ∀ n : ℕ, 2 < n →
    AllPartitionsContainPythagoreanTriple n →
    ∀ m : ℕ, n ≤ m → AllPartitionsContainPythagoreanTriple m

end Audit.A2535s3
