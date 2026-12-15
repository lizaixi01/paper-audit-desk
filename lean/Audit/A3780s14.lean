import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3780s14

open Classical

noncomputable def paperIndep {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (I : Finset V) : Prop :=
  ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v

noncomputable def paperIndependentSets {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Finset (Finset V) :=
  Finset.univ.filter (paperIndep G)

noncomputable def paperP {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (lam : ℝ) : ℝ :=
  ∑ I ∈ paperIndependentSets G, lam ^ I.card

noncomputable def paperDistanceSet {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : V) (k : ℕ) : Finset V :=
  Finset.univ.filter (fun v => G.dist w v = k)

noncomputable def paperDistanceTail {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : V) (k : ℕ) : Finset V :=
  Finset.univ.filter (fun v => k ≤ G.dist w v)

noncomputable def paperDeletedP {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : V) (lam : ℝ) : ℝ :=
  ∑ I ∈ paperIndependentSets G,
    if w ∈ I ∨ ∃ v ∈ I, G.Adj w v then 0 else lam ^ I.card

noncomputable def paperF {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (w : V) (u : V) : ℕ :=
  (G.neighborSet u \ {v | G.dist w v = 1}).ncard

noncomputable def claim_1 : Prop :=
  ∀ (V : Type*) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : V) (lam : ℝ),
    G.Connected →
    (∀ v, G.degree v ≤ G.degree w) →
    0 < lam →
    lam * paperDeletedP G w lam =
      lam *
        (∏ v ∈ paperDistanceSet G w 2,
          Real.rpow (((paperF G w v : ℝ) + 1) * lam + 1)
            (1 / ((paperF G w v : ℝ) + 1))) *
        (∏ v ∈ paperDistanceTail G w 3,
          Real.rpow (((G.degree v : ℝ) + 1) * lam + 1)
            (1 / ((G.degree v : ℝ) + 1)))

end Audit.A3780s14
