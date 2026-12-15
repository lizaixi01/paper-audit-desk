import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s37

noncomputable def spectralRadiusMax (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  sSup (spectrum ℝ (G.adjMatrix ℝ))

def irregularGraph (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ u v : V, G.degree u ≠ G.degree v

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    4 ≤ Fintype.card V →
    irregularGraph V G →
    spectralRadiusMax V G - 2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) >
      1 / ((Fintype.card V : ℝ) * (G.maxDegree : ℝ) + 2 * (Fintype.card V : ℝ))

end Audit.A3835s37
