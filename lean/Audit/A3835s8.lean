import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s8

noncomputable def spectralRadius {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  letI : DecidableRel G.Adj := Classical.decRel _
  sSup {x : ℝ | ∃ v : V → ℝ, v ≠ 0 ∧ Matrix.mulVec (G.adjMatrix ℝ) v = x • v}

noncomputable def graphSize {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  letI : DecidableRel G.Adj := Classical.decRel _
  G.edgeFinset.card

def claim_1 : Prop :=
  ∀ {V : Type*} [Fintype V] (G : SimpleGraph V),
    2 * (graphSize G : ℝ) / (Fintype.card V : ℝ) ≤ spectralRadius G

end Audit.A3835s8
