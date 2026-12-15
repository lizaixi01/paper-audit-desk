import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3560s14

structure ChipGraph where
  Vertex : Type
  vertexFintype : Fintype Vertex
  verticesDecidableEq : DecidableEq Vertex
  edges : Multiset (Vertex × Vertex)
  edgeSymmetric : ∀ e ∈ edges, (e.2, e.1) ∈ edges
  looplessEdges : ∀ e ∈ edges, e.1 ≠ e.2
  adjacent : Vertex → Vertex → Prop
  adjacentEq : ∀ a b, adjacent a b ↔ ((a, b) ∈ edges ∨ (b, a) ∈ edges)
  connected : ∀ a b, Relation.ReflTransGen adjacent a b
  degree : Vertex → ℕ
  outdegree : Vertex → Set Vertex → ℕ
  j : Vertex → Vertex → ℚ
  jGrounded : ∀ p, j p p = 0
  jSymmetric : ∀ p r, j p r = j r p
  jNonnegative : ∀ p r, 0 ≤ j p r
  step1 : (Vertex → ℤ) → Vertex → ℤ
  step2 : (Vertex → ℤ) → Vertex → ℤ
  step3 : (Vertex → ℤ) → Vertex → ℤ
  step2BorrowingMoves : (Vertex → ℤ) → ℕ
  step3FiringMoves : (Vertex → ℤ) → ℕ

def ChipGraph.Kplus (G : ChipGraph) : G.Vertex → ℤ :=
  fun v => (G.degree v : ℤ) - 1

def ChipGraph.b (G : ChipGraph) (q : G.Vertex) (D : G.Vertex → ℤ) : ℚ :=
  ∑ v ∈ G.vertexFintype.elems, ∑ p ∈ G.vertexFintype.elems, G.j p v * (D v : ℚ)

def claim_1 : Prop :=
  ∀ (G : ChipGraph) (q : G.Vertex) (D : G.Vertex → ℤ),
    ((G.step2BorrowingMoves (G.step1 D) : ℕ) : ℚ)
      ≤ G.b q (G.Kplus - G.step1 D)
    ∧
    ((G.step3FiringMoves (G.step2 (G.step1 D)) : ℕ) : ℚ)
      ≤ G.b q (G.step2 (G.step1 D))

end Audit.A3560s14
