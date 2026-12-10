import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Pairwise
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace Audit.A1769

def mergeParts {n : Nat} (A : Finset (Fin n)) : List (Finset (Fin n)) → Finset (Fin n)
  | [] => A
  | B :: rest => mergeParts (A ∪ B) rest

def overlaps {n : Nat} (A : Finset (Fin n)) : List (Finset (Fin n)) → List (Finset (Fin n))
  | [] => []
  | B :: rest => A ∩ B :: overlaps (A ∪ B) rest

def meetingOrder {n : Nat} (A : Finset (Fin n)) : List (Finset (Fin n)) → Prop
  | [] => True
  | B :: rest => (A ∩ B).Nonempty ∧ meetingOrder (A ∪ B) rest

def memberCount {n : Nat} (x : Fin n) : List (Finset (Fin n)) → ℕ
  | [] => 0
  | A :: rest => (if x ∈ A then 1 else 0) + memberCount x rest

def claim_1 : Prop :=
  ∀ (n : Nat) (f : Finset (Fin n) → ℝ) (S : Finset (Fin n)) (parts : List (Finset (Fin n))),
    (∀ A B, f (A ∪ B) + f (A ∩ B) ≤ f A + f B) →
    parts ≠ [] → meetingOrder S parts → (∀ x, memberCount x (S :: parts) ≤ 2) →
    let P := overlaps S parts
    P.length = parts.length ∧
      (∀ A ∈ P, Finset.Nonempty A) ∧
      P.Pairwise Disjoint ∧
      (∀ x, (∃ A ∈ P, x ∈ A) ↔ memberCount x (S :: parts) = 2) ∧
      f (mergeParts S parts) + (P.map f).sum ≤ f S + (parts.map f).sum

end Audit.A1769
