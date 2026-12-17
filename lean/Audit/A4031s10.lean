import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4031s10

open scoped Classical

/-- Lower-bound product `P_G^-(λ) = ∏_{v ∈ V(G)} ((d_v + 1) λ + 1) ^ (1 / (d_v + 1))`. -/
noncomputable def lowerBound {V : Type} [Fintype V] (G : SimpleGraph V) (lam : ℝ) : ℝ :=
  ∏ v : V, (((G.degree v : ℝ) + 1) * lam + 1) ^ (1 / ((G.degree v : ℝ) + 1))

/-- Equation (3) on p. 6 of arXiv:1805.04021v3:
For a finite connected simple graph G, a vertex w of maximum degree in G, and λ > 0,
P_{G - w}^-(λ) + λ P_{G - w - N(w)}^-(λ) ≥ P_G^-(λ). -/
def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (w : V) (lam : ℝ),
    G.Connected → (∀ v : V, G.degree v ≤ G.degree w) → 0 < lam →
      lowerBound G lam ≤
        lowerBound (G.induce {v : V | v ≠ w}) lam +
        lam * lowerBound (G.induce {v : V | v ≠ w ∧ ¬ G.Adj w v}) lam

end Audit.A4031s10
