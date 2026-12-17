import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Finite

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4031s11

open scoped Classical

/-- Independent set polynomial `P_G(λ) = ∑_{I ∈ I(G)} λ ^ |I|`. -/
noncomputable def indepPoly {V : Type} [Fintype V] (G : SimpleGraph V) (lam : ℝ) : ℝ :=
  ∑ I ∈ (Finset.univ : Finset (Finset V)).filter (fun I => ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v),
    lam ^ I.card

/-- Lower-bound product `P_G^-(λ) = ∏_{v ∈ V(G)} ((d_v + 1) λ + 1) ^ (1 / (d_v + 1))`. -/
noncomputable def lowerBound {V : Type} [Fintype V] (G : SimpleGraph V) (lam : ℝ) : ℝ :=
  ∏ v : V, (((G.degree v : ℝ) + 1) * lam + 1) ^ (1 / ((G.degree v : ℝ) + 1))

/-- A simple graph G is a disjoint union of cliques iff adjacency is transitive on distinct vertices. -/
def IsDisjointUnionOfCliques {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ u v w : V, G.Adj u v → G.Adj v w → u ≠ w → G.Adj u w

/-- Theorem 1.7 of arXiv:1805.04021v3:
For any finite simple graph G and λ > 0,
P_G(λ) ≥ ∏_{v ∈ V(G)} ((d_v + 1) λ + 1) ^ (1 / (d_v + 1)),
with equality if and only if G is a disjoint union of cliques. -/
def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (lam : ℝ), 0 < lam →
    lowerBound G lam ≤ indepPoly G lam ∧
    (indepPoly G lam = lowerBound G lam ↔ IsDisjointUnionOfCliques G)

end Audit.A4031s11
