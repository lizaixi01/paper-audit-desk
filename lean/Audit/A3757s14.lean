import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3757s14

def indSetPoly {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ) : ℝ :=
  ∑ I ∈ (Finset.univ : Finset V).powerset.filter
      (fun I => ∀ u ∈ I, ∀ v ∈ I, u ≠ v → ¬ G.Adj u v), lam ^ I.card

noncomputable def neighborsInLayer {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w v : V) (k : ℕ) : ℕ :=
  ((G.neighborFinset v).filter (fun u => G.dist w u = k)).card

noncomputable def remainingNeighbors {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w v : V) : ℕ :=
  ((G.neighborFinset v).filter (fun u => G.dist w u ≠ 1)).card

noncomputable def claim_1 : Prop :=
  ∀ (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (w : V) (Δ : ℕ) (lam : ℝ),
    G.Preconnected →
    (∀ v : V, G.degree v ≤ Δ) →
    G.degree w = Δ →
    0 < lam →
    lam * indSetPoly
        (G.induce {v : V | v ≠ w ∧ ¬ G.Adj w v}) lam =
      lam *
        (∏ v ∈ (Finset.univ : Finset V).filter
            (fun v => G.dist w v = 2),
          Real.rpow
            ((((remainingNeighbors G w v : ℝ) + 1) * lam + 1))
            (1 / ((remainingNeighbors G w v : ℝ) + 1))) *
        (∏ v ∈ (Finset.univ : Finset V).filter
            (fun v => 3 ≤ G.dist w v),
          Real.rpow
            ((((G.degree v : ℝ) + 1) * lam + 1))
            (1 / ((G.degree v : ℝ) + 1)))

end Audit.A3757s14
