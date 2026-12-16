import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3322s19

noncomputable def distVertexEdge {V : Type} (G : SimpleGraph V) (v : V) (e : Sym2 V) : ℕ :=
  min (G.dist v e.out.1) (G.dist v e.out.2)

def IsEdgeMetricGenerator {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ e1 e2 : ↥G.edgeSet, e1 ≠ e2 → ∃ w ∈ S, distVertexEdge G w e1.1 ≠ distVertexEdge G w e2.1

noncomputable def edim {V : Type} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset V, S.card = k ∧ IsEdgeMetricGenerator G S}

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (n : ℕ),
    G.Connected → Fintype.card V = n →
    (∃ u v : V, u ≠ v ∧ G.degree u = n - 1 ∧ G.degree v = n - 1) → edim G = n - 1

end Audit.A3322s19
