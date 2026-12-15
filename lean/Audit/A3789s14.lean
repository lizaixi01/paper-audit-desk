import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3789s14

open Classical in
noncomputable def indepSetPoly {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ) : ℝ :=
  ∑ I ∈ Finset.univ.powerset.filter (fun s : Finset V =>
    ∀ a ∈ s, ∀ b ∈ s, ¬ G.Adj a b), lam ^ I.card

open Classical in
noncomputable def claim_1 : Prop :=
  ∀ (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected →
    ∀ (Δ : ℕ) (w : V),
      (∀ v : V, G.degree v ≤ Δ) →
      G.degree w = Δ →
      ∀ (lam : ℝ), 0 < lam →
        let Vk : ℕ → Finset V := fun k =>
          Finset.univ.filter (fun v => G.dist w v = k)
        let Vge : ℕ → Finset V := fun k =>
          Finset.univ.filter (fun v => k ≤ G.dist w v)
        let e : V → ℕ := fun u =>
          ((G.neighborFinset u) ∩ Vk 1).card
        let f : V → ℕ := fun u =>
          ((G.neighborFinset u) \ Vk 1).card
        let Gdel : SimpleGraph {v : V // v ≠ w ∧ ¬ G.Adj w v} :=
          G.induce {v | v ≠ w ∧ ¬ G.Adj w v}
        (∀ u ∈ Vk 2, e u + f u = G.degree u) ∧
        lam * indepSetPoly Gdel lam =
          lam *
            (∏ v ∈ Vk 2,
              (((f v : ℝ) + 1) * lam + 1) ^ ((1 : ℝ) / ((f v : ℝ) + 1))) *
            (∏ v ∈ Vge 3,
              (((G.degree v : ℝ) + 1) * lam + 1) ^
                ((1 : ℝ) / ((G.degree v : ℝ) + 1)))

end Audit.A3789s14
