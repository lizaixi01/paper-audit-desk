import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3789s15

open Finset

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    ∀ (w : V), ∀ (Δ : ℕ), G.Connected → G.degree w = Δ → (∀ v, G.degree v ≤ Δ) →
    ∀ lam : ℝ, lam > 0 →
    let V1 : Finset V := G.neighborFinset w
    let V2 : Finset V := univ.filter (fun v => G.dist w v = 2)
    let f : V → ℕ := fun v => (G.neighborFinset v).card - ((G.neighborFinset v) ∩ V1).card
    (∏ v ∈ V1, ((G.degree v : ℝ) * lam + 1) ^ (1 / (G.degree v : ℝ))) +
      lam * ∏ v ∈ V2, (((f v + 1 : ℝ) * lam + 1) ^ (1 / (f v + 1 : ℝ)) /
        (((G.degree v : ℝ) + 1) * lam + 1) ^ (1 / ((G.degree v : ℝ) + 1))) ≥
      ((Δ + 1 : ℝ) * lam + 1) ^ (1 / (Δ + 1 : ℝ)) *
        ∏ v ∈ V1, ((G.degree v : ℝ) * lam + 1) ^ (1 / (G.degree v : ℝ))

end Audit.A3789s15
