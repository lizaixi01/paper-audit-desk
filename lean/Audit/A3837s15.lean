import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3837s15

def fcount {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (w v : V) : Nat :=
  ((G.neighborFinset v).filter (fun u => ¬ G.Adj w u)).card

def claim_1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) (lam : ℝ),
    G.Preconnected →
    lam > 0 →
    (∀ v : V, G.degree v ≤ G.degree w) →
    (∏ v ∈ Finset.univ.filter (fun v => G.dist w v = 1), ((G.degree v : ℝ) * lam + 1) ^ ((1 : ℝ) / (G.degree v : ℝ)))
      + lam * (∏ v ∈ Finset.univ.filter (fun v => G.dist w v = 2),
          (((fcount G w v : ℝ) + 1) * lam + 1) ^ ((1 : ℝ) / ((fcount G w v : ℝ) + 1))
            / (((G.degree v : ℝ) + 1) * lam + 1) ^ ((1 : ℝ) / ((G.degree v : ℝ) + 1)))
      ≥ (((G.degree w : ℝ) + 1) * lam + 1) ^ ((1 : ℝ) / ((G.degree w : ℝ) + 1))
        * (∏ v ∈ Finset.univ.filter (fun v => G.dist w v = 1), ((G.degree v : ℝ) * lam + 1) ^ ((1 : ℝ) / (G.degree v : ℝ)))

end Audit.A3837s15
