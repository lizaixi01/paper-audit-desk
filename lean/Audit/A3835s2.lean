import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s2

open Classical in
/-- mu(G): the maximum eigenvalue of the adjacency matrix of G,
defined as the largest real root of its characteristic polynomial. -/
noncomputable def mu (V : Type) [Fintype V] (G : SimpleGraph V) : ℝ :=
  sSup {x : ℝ | (G.adjMatrix ℝ).charpoly.eval x = 0}

open Classical in
/-- k_s(G): the number of s-cliques of G. -/
noncomputable def kcl (V : Type) [Fintype V] (G : SimpleGraph V) (s : ℕ) : ℕ :=
  (G.cliqueFinset s).card

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (r : ℕ),
    G.CliqueFree (r + 1) →
      mu V G ^ r ≤
        ∑ s ∈ Finset.Icc 2 r, ((s : ℝ) - 1) * (kcl V G s : ℝ) * mu V G ^ (r - s)

end Audit.A3835s2
