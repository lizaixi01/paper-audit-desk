import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2686s6

def InducedEdgeCount
    {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) : ℕ :=
  (Finset.sum X (fun x =>
    (Finset.filter (fun y => G.Adj x y) X).card)) / 2

def IndependentSetCount
    {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) : ℕ :=
  (Finset.filter
    (fun X : Finset V => InducedEdgeCount G X = 0)
    ((Finset.univ : Finset V).powersetCard t)).card

def claim_1 : Prop :=
  ∀ (n r R t : ℕ)
    (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (alpha : ℝ),
    Fintype.card V = n →
    0 ≤ alpha →
    alpha ≤ 1 →
    Real.exp (-alpha * (r : ℝ)) * (n : ℝ) ≤ (R : ℝ) →
    (∀ X : Finset V, R ≤ X.card →
      (2 : ℝ) * (InducedEdgeCount G X : ℝ) ≥
        alpha * (X.card : ℝ) ^ 2) →
    r ≤ t →
    IndependentSetCount G t ≤ Nat.choose n r * Nat.choose R (t - r)

end Audit.A2686s6
