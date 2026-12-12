import Mathlib

set_option autoImplicit false

namespace Audit.A1984s2

def vertexCountOfDegree {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (i : ℕ) : ℕ :=
  (Finset.univ.filter fun v => G.degree v = i).card

def edgeCountOfDegrees {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (i j : ℕ) : ℕ :=
  (G.edgeFinset.filter fun e =>
    ∃ u v, e = s(u, v) ∧
      ((G.degree u = i ∧ G.degree v = j) ∨ (G.degree u = j ∧ G.degree v = i))).card

def IsChemicalTricyclicGraph {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (n : ℕ) : Prop :=
  Fintype.card α = n ∧ G.Connected ∧ (∀ v, G.degree v ≤ 4) ∧
    G.edgeFinset.card = n + 2

def IsGamma51 {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (n : ℕ) : Prop :=
  IsChemicalTricyclicGraph G n ∧ vertexCountOfDegree G 1 ≤ 1 ∧
    vertexCountOfDegree G 4 = 1 ∧ vertexCountOfDegree G 3 = 3 ∧
    vertexCountOfDegree G 2 = n - 5 ∧ vertexCountOfDegree G 1 = 1

def claim_1 : Prop :=
  ∀ (n : ℕ) {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (G : SimpleGraph α) [DecidableRel G.Adj],
    IsGamma51 G n →
      edgeCountOfDegrees G 1 2 = 1 ∧
      edgeCountOfDegrees G 1 3 = 0 ∧
      edgeCountOfDegrees G 1 4 = 0 ∧
      edgeCountOfDegrees G 2 3 = 4 ∧
      edgeCountOfDegrees G 2 4 = 3 ∧
      edgeCountOfDegrees G 3 3 = 2 ∧
      edgeCountOfDegrees G 3 4 = 1 ∧
      edgeCountOfDegrees G 4 4 = 1 ∧
      edgeCountOfDegrees G 2 2 = n - 9

end Audit.A1984s2
