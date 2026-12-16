import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s56

noncomputable def graphDegree {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
  Nat.card (G.neighborSet v)

noncomputable def graphMaxDegree {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  Finset.univ.sup (graphDegree G)

noncomputable def graphMinDegree {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ := by
  classical
  exact if h : (Finset.univ : Finset (Fin n)).Nonempty then
    (Finset.univ.image (graphDegree G)).min' (h.image _)
  else
    0

def IsSubregular {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  graphMaxDegree G - graphMinDegree G = 1 ∧
  ∃ u : Fin n, ∀ v : Fin n, v ≠ u → ∀ w : Fin n, w ≠ u → graphDegree G v = graphDegree G w

def claim_1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ G : SimpleGraph (Fin n),
    graphMaxDegree G ≠ graphMinDegree G → IsSubregular G →
    (∃! v : Fin n, graphDegree G v = graphMaxDegree G) ∨
    (∃! v : Fin n, graphDegree G v = graphMinDegree G)

end Audit.A3835s56
