import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3757s14

open Classical in
noncomputable def indepPoly {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (lam : ℝ) : ℝ :=
  ∑ s : Finset V,
    (if (∀ a ∈ s, ∀ b ∈ s, ¬ G.Adj a b) then lam ^ (s.card : ℕ) else 0)

open Classical in
noncomputable def distSet {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : V) (k : ℕ) : Finset V :=
  Finset.univ.filter (fun v => SimpleGraph.dist G w v = k)

open Classical in
noncomputable def distGeSet {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : V) (k : ℕ) : Finset V :=
  Finset.univ.filter (fun v => k ≤ SimpleGraph.dist G w v)

open Classical in
noncomputable def eCount {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : V) (u : V) : ℕ :=
  (G.neighborFinset u ∩ distSet G w 1).card

open Classical in
noncomputable def fCount {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : V) (u : V) : ℕ :=
  G.degree u - eCount G w u

open Classical in
noncomputable def claim_1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (w : V) (lam : ℝ),
    G.Connected →
    (∃ Δ : ℕ, G.degree w = Δ ∧ ∀ v : V, G.degree v ≤ Δ) →
    lam * indepPoly (G.induce {x | x ∉ ({w} ∪ G.neighborSet w)}) lam
      = lam
          * ∏ v ∈ distSet G w 2,
              (((fCount G w v : ℝ) + 1) * lam + 1) ^ (1 / ((fCount G w v : ℝ) + 1))
          * ∏ v ∈ distGeSet G w 3,
              (((G.degree v : ℝ) + 1) * lam + 1) ^ (1 / ((G.degree v : ℝ) + 1))

end Audit.A3757s14
