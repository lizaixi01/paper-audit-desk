import Mathlib.Data.Finset.Card

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4059s8

-- The two vertex classes are indexed from zero.
abbrev B8Cell := Fin 5 × Fin 4
abbrev B8Pair := B8Cell × B8Cell

def b8Free (s : Finset B8Cell) : Prop :=
  ¬ ∃ (i k : Fin 5) (j l : Fin 4),
    i ≠ k ∧ j ≠ l ∧ (i, j) ∈ s ∧ (i, l) ∈ s ∧ (k, j) ∈ s ∧ (k, l) ∈ s

def b8Occupied (s : Finset B8Cell) (d : Finset B8Pair) (c : B8Cell) : Prop :=
  c ∈ s ∨ ∃ e ∈ d, c = e.1 ∨ c = e.2

-- Either ordering represents a 2-edge. Simplicity prevents counting both.
def b8SimpleNondegenerate (s : Finset B8Cell) (d : Finset B8Pair) : Prop :=
  (∀ e ∈ d, e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2 ∧ e.1 ∉ s ∧ e.2 ∉ s) ∧
  (∀ e ∈ d, ∀ f ∈ d, e ≠ f →
    e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2)

-- Under nondegeneracy the exclusions on k and l make all five cells distinct.
def b8Admissible (s : Finset B8Cell) (d : Finset B8Pair) : Prop :=
  b8Free s ∧
  (∀ t : Finset B8Cell, b8Free t → t.card ≤ s.card) ∧
  b8SimpleNondegenerate s d ∧
  ∀ (i p : Fin 5) (j q : Fin 4), ((i, j), (p, q)) ∈ d →
    ¬ (b8Occupied s d (i, q) ∧ b8Occupied s d (p, j)) ∧
    ¬ ∃ (k : Fin 5) (l : Fin 4),
      k ≠ i ∧ k ≠ p ∧ l ≠ j ∧ l ≠ q ∧
      b8Occupied s d (k, l) ∧ b8Occupied s d (k, j) ∧ b8Occupied s d (k, q) ∧
      b8Occupied s d (i, l) ∧ b8Occupied s d (p, l)

def claim_1 : Prop :=
  (∃ (s : Finset B8Cell) (d : Finset B8Pair), b8Admissible s d ∧ s.card + d.card = 11) ∧
  (∀ (s : Finset B8Cell) (d : Finset B8Pair), b8Admissible s d → s.card + d.card ≤ 11)

end Audit.A4059s8
