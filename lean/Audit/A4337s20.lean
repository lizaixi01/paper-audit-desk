import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.Card

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4337s20

/-- Co-hyperedge graph (primal graph) of the open neighborhood hypergraph ONH(G):
distinct vertices u, v are adjacent iff they share a common neighbor in G. -/
def onhGraph {V : Type*} (G : SimpleGraph V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ x : V, G.Adj x u ∧ G.Adj x v
  symm := ⟨fun _ _ ⟨hne, x, hu, hv⟩ => ⟨hne.symm, x, hv, hu⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- A 2-coloring (bipartition) c : V → Bool of G has no monochromatic edges. -/
def IsBipartition {V : Type*} (G : SimpleGraph V) (c : V → Bool) : Prop :=
  ∀ u v : V, G.Adj u v → c u ≠ c v

/-- Theorem 2.5 (bipartite clause, p. 4) of arXiv:1606.08143v1:
The ONH of a connected bipartite graph consists of two components,
which are induced by the two partite sets of the graph. -/
def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (c : V → Bool),
    G.Connected →
    IsBipartition G c →
    (∃ u : V, c u = false) ∧
    (∃ v : V, c v = true) ∧
    (∀ u v : V, (onhGraph G).Reachable u v ↔ c u = c v)

end Audit.A4337s20
