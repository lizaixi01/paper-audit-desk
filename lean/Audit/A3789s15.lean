import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3789s15

noncomputable def Vk {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : V) (k : ℕ) : Finset V :=
  Finset.univ.filter (fun v => G.dist w v = k)

noncomputable def dgr {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : ℝ :=
  (G.degree v : ℝ)

noncomputable def frem {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w u : V) : ℝ :=
  ((G.neighborFinset u).filter (fun v => G.dist w v ≠ 1)).card

noncomputable def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected →
    ∀ (w : V) (lam : ℝ), 0 < lam → (∀ v : V, G.degree v ≤ G.degree w) →
      (∏ v ∈ Vk G w 1, (dgr G v * lam + 1) ^ (1 / dgr G v))
        + lam * ∏ v ∈ Vk G w 2,
            (((frem G w v + 1) * lam + 1) ^ (1 / (frem G w v + 1))
              / ((dgr G v + 1) * lam + 1) ^ (1 / (dgr G v + 1)))
        ≥ ((dgr G w + 1) * lam + 1) ^ (1 / (dgr G w + 1))
          * ∏ v ∈ Vk G w 1, (dgr G v * lam + 1) ^ (1 / dgr G v)

end Audit.A3789s15
