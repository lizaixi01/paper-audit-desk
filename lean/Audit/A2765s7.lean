import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2765s7

noncomputable def adjacencyMatrixReal {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℝ :=
  fun i j => if G.Adj i j then 1 else 0

noncomputable def smallestAdjEigenvalue {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  sInf (spectrum ℝ (adjacencyMatrixReal G))

def claim_1 : Prop :=
  ∀ (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    0 < Fintype.card V →
    smallestAdjEigenvalue G <
      -(2 / (G.cliqueNum : ℝ)) *
        ((2 * (G.edgeFinset.card : ℝ)) / (Fintype.card V : ℝ) ^ 2) ^ G.cliqueNum *
        (Fintype.card V : ℝ)

end Audit.A2765s7
