import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3649s25

open Finset SimpleGraph

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj], 4 ≤ Fintype.card V →
    G.maxDegree = G.minDegree + 1 →
    ((∃! v : V, G.degree v = G.minDegree) ∨ (∃! v : V, G.degree v = G.maxDegree)) →
    1 ≤ G.minDegree ∧ (Fintype.card V : ℝ) < 2 * (G.edgeFinset.card : ℝ)

end Audit.A3649s25
