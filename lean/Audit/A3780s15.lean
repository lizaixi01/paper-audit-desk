import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3780s15

noncomputable def layer {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (w : V) (k : ℕ) : Finset V :=
  Finset.univ.filter fun v => G.dist w v = k

def fVal {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) (v : V) : ℕ :=
  ((G.neighborFinset v).filter fun u => ¬ G.Adj w u).card

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) (w : V) (lam : ℝ),
    0 < lam →
    G.Preconnected →
    (∀ v : V, G.degree v ≤ Δ) →
    G.degree w = Δ →
    (∏ v ∈ layer G w 1, ((G.degree v : ℝ) * lam + 1) ^ (1 / (G.degree v : ℝ)))
      + lam * (∏ v ∈ layer G w 2,
          (((fVal G w v : ℝ) + 1) * lam + 1) ^ (1 / ((fVal G w v : ℝ) + 1))
            / (((G.degree v : ℝ) + 1) * lam + 1) ^ (1 / ((G.degree v : ℝ) + 1)))
      ≥ (((Δ : ℝ) + 1) * lam + 1) ^ (1 / ((Δ : ℝ) + 1))
        * (∏ v ∈ layer G w 1, ((G.degree v : ℝ) * lam + 1) ^ (1 / (G.degree v : ℝ)))

end Audit.A3780s15
