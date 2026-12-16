import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3789s14

open Classical

noncomputable def indepPoly {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (lam : ℝ) : ℝ :=
  ∑ I ∈ Finset.univ.powerset.filter
      (fun I : Finset V => ∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬ G.Adj x y),
    lam ^ (I.card : ℕ)

noncomputable def distFin {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : V) (k : ℕ) : Finset V :=
  Finset.univ.filter (fun v => G.dist w v = k)

noncomputable def fcount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w v : V) : ℕ :=
  (G.neighborFinset v \ distFin G w 1).card

def claim_1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    G.Connected →
    ∀ w : V, (∀ v : V, G.degree v ≤ G.degree w) →
    ∀ lam : ℝ, 0 < lam →
      lam * indepPoly (G.induce {v | v ≠ w ∧ v ∉ G.neighborFinset w}) lam
        = lam
            * ∏ v ∈ Finset.univ.filter (fun v => G.dist w v = 2),
                (((fcount G w v + 1 : ℕ) : ℝ) * lam + 1)
                  ^ (1 / ((fcount G w v + 1 : ℕ) : ℝ))
            * ∏ v ∈ Finset.univ.filter (fun v => 3 ≤ G.dist w v),
                (((G.degree v + 1 : ℕ) : ℝ) * lam + 1)
                  ^ (1 / ((G.degree v + 1 : ℕ) : ℝ))

end Audit.A3789s14
