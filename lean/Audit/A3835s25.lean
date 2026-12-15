import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s25

def IsIrregular {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ u v : V, G.degree u ≠ G.degree v

def IsSubregular {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  G.maxDegree - G.minDegree = 1 ∧
    ∃ v : V, ∃ d : ℕ, ∀ u : V, u ≠ v → G.degree u = d

def claim_1 : Prop :=
  ∀ (V : Type*) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj],
    4 ≤ Fintype.card V → IsIrregular G → IsSubregular G →
      ((∃! v : V, G.degree v = G.maxDegree) ∨
        (∃! v : V, G.degree v = G.minDegree)) ∧
      1 ≤ G.minDegree ∧
      (Fintype.card V : ℝ) / 2 < (G.edgeFinset.card : ℝ)

end Audit.A3835s25
