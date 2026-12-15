import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s22

noncomputable def adjacencySpectralRadius {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  sSup {x : ℝ | ∃ v : V → ℝ, v ≠ 0 ∧
    (G.adjMatrix ℝ).mulVec v = x • v}

def claim_1 : Prop :=
  ∀ (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj],
    4 ≤ Fintype.card V →
    (Finset.univ.filter (fun v : V => G.degree v = Fintype.card V - 2)).card =
      Fintype.card V - 2 →
    (Finset.univ.filter (fun v : V => G.degree v = Fintype.card V - 1)).card = 2 →
    adjacencySpectralRadius G -
        2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) >
      1 / (2 * (G.edgeFinset.card : ℝ) + 2 * (Fintype.card V : ℝ))

end Audit.A3835s22
