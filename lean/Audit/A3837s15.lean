import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3837s15

noncomputable def distLevel (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : V) (k : ℕ) : Finset V :=
  Finset.univ.filter (fun v => G.dist w v = k)

noncomputable def remainingNbrCount (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w v : V) : ℕ :=
  ((G.neighborFinset v).filter (fun u => G.dist w u ≠ 1)).card

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected →
    ∀ (w : V) (Δ : ℕ), G.degree w = Δ → (∀ v : V, G.degree v ≤ Δ) →
    ∀ lam : ℝ, 0 < lam →
      (∏ v ∈ distLevel V G w 1,
          ((G.degree v : ℝ) * lam + 1) ^ (1 / (G.degree v : ℝ)))
        + lam * (∏ v ∈ distLevel V G w 2,
            (((remainingNbrCount V G w v : ℝ) + 1) * lam + 1)
                ^ (1 / ((remainingNbrCount V G w v : ℝ) + 1))
              / (((G.degree v : ℝ) + 1) * lam + 1)
                  ^ (1 / ((G.degree v : ℝ) + 1)))
        ≥ (((Δ : ℝ) + 1) * lam + 1) ^ (1 / ((Δ : ℝ) + 1))
          * (∏ v ∈ distLevel V G w 1,
              ((G.degree v : ℝ) * lam + 1) ^ (1 / (G.degree v : ℝ)))

end Audit.A3837s15
