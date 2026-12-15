import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3761s14

def IsIndepSet (V : Type) (G : SimpleGraph V) (I : Finset V) : Prop :=
  ∀ u ∈ I, ∀ v ∈ I, u ≠ v → ¬ G.Adj u v

noncomputable def DeletedIndPoly (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (lam : ℝ) : ℝ := by
  classical
  exact ∑ I : Finset V, if I ⊆ S ∧ IsIndepSet V G I then lam ^ I.card else 0

def RemainingNeighbours (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (w v : V) : ℕ :=
  ((G.neighborFinset v).filter (fun u => u ≠ w ∧ ¬ G.Adj w u)).card

def NeighboursInV1 (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (w v : V) : ℕ :=
  ((G.neighborFinset v).filter (fun u => G.Adj w u)).card

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (Delta : ℕ) (w : V) (lam : ℝ),
    G.Connected →
    (∀ v : V, G.degree v ≤ Delta) →
    G.degree w = Delta →
    0 < lam →
    (∀ v : V, G.dist w v = 2 → NeighboursInV1 V G w v + RemainingNeighbours V G w v = G.degree v) →
    lam * DeletedIndPoly V G (Finset.univ.filter (fun v => v ≠ w ∧ ¬ G.Adj w v)) lam =
      lam *
        (∏ v ∈ Finset.univ.filter (fun v => G.dist w v = 2),
          Real.rpow (((RemainingNeighbours V G w v : ℝ) + 1) * lam + 1)
            (1 / ((RemainingNeighbours V G w v : ℝ) + 1))) *
        (∏ v ∈ Finset.univ.filter (fun v => 3 ≤ G.dist w v),
          Real.rpow (((G.degree v : ℝ) + 1) * lam + 1)
            (1 / ((G.degree v : ℝ) + 1)))

end Audit.A3761s14
