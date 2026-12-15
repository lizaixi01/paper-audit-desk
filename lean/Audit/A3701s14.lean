import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3701s14

open Classical in
noncomputable def indepSetFinsets {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Finset (Finset V) :=
  Finset.univ.powerset.filter (fun I => ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v)

open Classical in
noncomputable def indPoly {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (lam : ℝ) : ℝ :=
  ∑ I ∈ indepSetFinsets G, lam ^ I.card

open Classical in
noncomputable def layer {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : V) (k : ℕ) : Finset V :=
  Finset.univ.filter (fun v => G.dist w v = k)

open Classical in
noncomputable def layerGe {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : V) (k : ℕ) : Finset V :=
  Finset.univ.filter (fun v => k ≤ G.dist w v)

open Classical in
noncomputable def fNeighbors {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w v : V) : ℕ :=
  ((G.neighborFinset v).filter (fun u => ¬ G.Adj w u)).card

open Classical in
noncomputable def deleteClosedNhd {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (w : V) :
    SimpleGraph {v : V // v ≠ w ∧ ¬ G.Adj w v} :=
  G.induce {v : V | v ≠ w ∧ ¬ G.Adj w v}

def claim_1 : Prop :=
  ∀ (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (_hconn : G.Connected) (w : V) (_hw : ∀ v : V, G.degree v ≤ G.degree w)
    (lam : ℝ) (_hlam : 0 < lam),
    lam * indPoly (deleteClosedNhd G w) lam =
      lam * (∏ v ∈ layer G w 2,
          (((fNeighbors G w v : ℝ) + 1) * lam + 1) ^ (1 / ((fNeighbors G w v : ℝ) + 1)))
        * (∏ v ∈ layerGe G w 3,
          (((G.degree v : ℝ) + 1) * lam + 1) ^ (1 / ((G.degree v : ℝ) + 1)))

end Audit.A3701s14
