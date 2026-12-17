import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s52

open SimpleGraph

noncomputable def commonCount {V : Type} (G : SimpleGraph V) (x y : V) : ℕ :=
  (G.commonNeighbors x y).ncard

def pairCounts {V : Type} (G : SimpleGraph V) (lAdj lNonadj : ℕ) : Prop :=
  ∀ x y : V, x ≠ y →
    (G.Adj x y → commonCount G x y = lAdj) ∧
    (¬ G.Adj x y → commonCount G x y = lNonadj)

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d lAdj lNonadj : ℕ), lAdj ≤ lNonadj → G.Connected →
    (∀ v, G.degree v = d) → pairCounts G lAdj lNonadj →
      (d : ℝ)^2 - d * ((lAdj : ℝ) + 1 - lNonadj) > ((Fintype.card V : ℝ) - 1) * lNonadj ∧
      pairCounts G lAdj lNonadj

end Audit.A3835s52
