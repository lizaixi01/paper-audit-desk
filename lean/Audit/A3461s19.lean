import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3461s19

/-- The edge offsets of the 5-cycle
`v_{5(i-1)+1} v_{5(i-1)+2} v_{5(i-1)+4} v_{5(i-1)+5} v_{5(i-1)+3} v_{5(i-1)+1}`
inside the block of vertices belonging to `F_i`. -/
def cycleEdgeOffsets : Set (ℕ × ℕ) :=
  {(1, 2), (2, 4), (4, 5), (5, 3), (3, 1)}

/-- The adjacency relation of `G_k` on the vertex labels `v_1, ..., v_{5k}`:
the disjoint union of the cycles `F_1, ..., F_k` together with the edges
`v_{5j} v_{5j+1}` for `j ∈ [k-1]`. -/
def GkRel (k : ℕ) (a b : ℕ) : Prop :=
  (∃ i : ℕ, 1 ≤ i ∧ i ≤ k ∧ ∃ p ∈ cycleEdgeOffsets,
      a = 5 * (i - 1) + p.1 ∧ b = 5 * (i - 1) + p.2) ∨
  (∃ j : ℕ, 1 ≤ j ∧ j ≤ k - 1 ∧ a = 5 * j ∧ b = 5 * j + 1)

/-- The graph `G_k`, whose vertices are `v_1, ..., v_{5k}` (the vertex `v_t`
being represented by the element of `Fin (5 * k)` with value `t - 1`). -/
def Gk (k : ℕ) : SimpleGraph (Fin (5 * k)) :=
  SimpleGraph.fromRel (fun a b => GkRel k (a.val + 1) (b.val + 1))

/-- The order `n(G) = |V(G)|` of a graph `G`. -/
def graphOrder {V : Type*} [Fintype V] (_G : SimpleGraph V) : ℕ := Fintype.card V

def claim_1 : Prop :=
  ∀ k : ℕ, 2 ≤ k → (Gk k).Connected ∧ graphOrder (Gk k) = k

end Audit.A3461s19
