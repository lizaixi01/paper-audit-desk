import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3551s19

def UniformGraph {V : Type} (A : Finset (Finset V)) (k : ℕ) : Prop :=
  ∀ e ∈ A, e.card = k

def GraphNeighbourhood {V : Type} [DecidableEq V]
    (A : Finset (Finset V)) (S : Finset V) : Finset (Finset V) := by
  classical
  exact ((A.filter fun e => S ⊆ e).image fun e => e \ S)

def GraphMatching {V : Type} [DecidableEq V]
    (M : Finset (Finset V)) : Prop :=
  ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f

def CoveredVertices {V : Type} [DecidableEq V]
    (M : Finset (Finset V)) : Finset V := by
  classical
  exact M.biUnion id

def claim_1 : Prop := by
  classical
  exact
    ∀ k : ℕ, 2 ≤ k →
    ∀ a : ℝ, 0 < a →
    ∃ b : ℝ, 0 < b ∧
    ∀ D n : ℕ,
    ∀ A : Finset (Finset (Fin n)),
    UniformGraph A k →
    (∀ x : Fin n,
      (1 - b) * (D : ℝ) ≤ ((GraphNeighbourhood A {x}).card : ℝ) ∧
      ((GraphNeighbourhood A {x}).card : ℝ) ≤ (1 + b) * (D : ℝ)) →
    (∀ x y : Fin n, x ≠ y →
      ((GraphNeighbourhood A {x, y}).card : ℝ) < b * (D : ℝ)) →
    ∃ M : Finset (Finset (Fin n)),
      GraphMatching M ∧ M ⊆ A ∧
      (((CoveredVertices M).card : ℝ) ≥ (n : ℝ) - a * (n : ℝ))

end Audit.A3551s19
