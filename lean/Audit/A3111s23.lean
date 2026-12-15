import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3111s23

noncomputable def signlessLapQ {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Matrix V V ℝ := by
  classical
  exact fun i j => if i = j then (G.degree j : ℝ) else if G.Adj i j then 1 else 0

def IsOddCycleSubgraph {V : Type*} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) : Prop := by
  classical
  exact H ≤ G ∧ H.support.Nonempty ∧ H.Connected ∧
    (∀ v ∈ H.support, H.degree v = 2) ∧ Odd H.edgeFinset.card

noncomputable def numOddCycles {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : ℕ := by
  classical
  exact Nat.card {H : SimpleGraph V // IsOddCycleSubgraph G H}

def IsOddUnicyclicGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Prop := by
  classical
  exact G.Connected ∧ G.edgeFinset.card = Fintype.card V ∧ ¬ G.IsBipartite

def claim_1 : Prop :=
  ∀ (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    (numOddCycles G : ℝ) ≤ (signlessLapQ G).det / 4 ∧
    ((signlessLapQ G).det / 4 = (numOddCycles G : ℝ) ↔
      G.IsBipartite ∨ IsOddUnicyclicGraph G)

end Audit.A3111s23
