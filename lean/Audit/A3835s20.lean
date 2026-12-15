import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s20

noncomputable def adjacencySpectralRadius {V : Type*} [Fintype V]
    (A : Matrix V V ℝ) : ℝ :=
  sSup {x : ℝ | ∃ v : V → ℝ, v ≠ 0 ∧
    x = (dotProduct v (A.mulVec v)) / (dotProduct v v)}

noncomputable def graphSpectralRadius {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  adjacencySpectralRadius (G.adjMatrix ℝ)

def claim_1 : Prop :=
  ∀ (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    let n : ℕ := Fintype.card V
    let m : ℕ := G.edgeFinset.card
    4 ≤ n →
    (Finset.univ.filter (fun v => G.degree v = n - 2)).card = n - 2 →
    (Finset.univ.filter (fun v => G.degree v = n - 1)).card = 2 →
    graphSpectralRadius G - 2 * (m : ℝ) / (n : ℝ) >
      1 / (2 * (m : ℝ) + 2 * (n : ℝ))

end Audit.A3835s20
