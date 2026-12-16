import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3780s15

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def d (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : ℕ :=
  G.degree v

noncomputable def Vk (G : SimpleGraph V) (w : V) (k : ℕ) : Finset V :=
  Finset.univ.filter (fun v => G.dist w v = k)

noncomputable def f (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) (u : V) : ℕ :=
  ((G.neighborFinset u).filter (fun v => G.dist w v ≠ 1)).card

noncomputable def claim_1 : Prop :=
  ∀ (V : Type*) (_ : Fintype V) (_ : DecidableEq V)
    (G : SimpleGraph V) (_ : DecidableRel G.Adj) (_ : G.Connected)
    (Δ : ℕ) (w : V) (_ : d G w = Δ) (_ : ∀ v : V, d G v ≤ Δ)
    (lam : ℝ) (_ : 0 < lam),
    (∏ v ∈ Vk G w 1, ((d G v : ℝ) * lam + 1) ^ (1 / (d G v : ℝ)))
      + lam * ∏ v ∈ Vk G w 2,
        (((f G w v : ℝ) + 1) * lam + 1) ^ (1 / ((f G w v : ℝ) + 1))
          / (((d G v : ℝ) + 1) * lam + 1) ^ (1 / ((d G v : ℝ) + 1))
    ≥ (((Δ : ℝ) + 1) * lam + 1) ^ (1 / ((Δ : ℝ) + 1))
      * ∏ v ∈ Vk G w 1, ((d G v : ℝ) * lam + 1) ^ (1 / (d G v : ℝ))

end Audit.A3780s15
