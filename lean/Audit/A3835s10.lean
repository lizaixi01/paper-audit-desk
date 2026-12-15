import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s10

noncomputable def adjMatrixReal {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℝ :=
  Matrix.of (fun i j => if G.Adj i j then 1 else 0)

noncomputable def adjacencyEigenvaluesReal {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Set ℝ :=
  {x | ∃ v : V → ℝ, v ≠ 0 ∧ (adjMatrixReal G).mulVec v = x • v}

noncomputable def spectralRadiusReal {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  sSup (adjacencyEigenvaluesReal G)

def claim_1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    4 ≤ n →
    (∃ u v : Fin n, G.degree u ≠ G.degree v) →
    2 ≤ G.maxDegree - G.minDegree →
    let m : ℝ := (G.edgeFinset.card : ℝ)
    let μ : ℝ := spectralRadiusReal G
    (∑ u : Fin n, ((G.degree u : ℝ) - 2 * m / (n : ℝ)) ^ 2) ≥ 2 ∧
    2 > 2 * m / (m + (n : ℝ)) + (n : ℝ) / (4 * (m + (n : ℝ)) ^ 2) ∧
    μ ≥ Real.sqrt ((1 / (n : ℝ)) * ∑ u : Fin n, (G.degree u : ℝ) ^ 2) ∧
    Real.sqrt ((1 / (n : ℝ)) * ∑ u : Fin n, (G.degree u : ℝ) ^ 2)
      = Real.sqrt ((1 / (n : ℝ)) * (∑ u : Fin n, ((G.degree u : ℝ) - 2 * m / (n : ℝ)) ^ 2)
        + 4 * m ^ 2 / (n : ℝ) ^ 2) ∧
    Real.sqrt ((1 / (n : ℝ)) * (∑ u : Fin n, ((G.degree u : ℝ) - 2 * m / (n : ℝ)) ^ 2)
      + 4 * m ^ 2 / (n : ℝ) ^ 2) > 2 * m / (n : ℝ) + 1 / (2 * m + 2 * (n : ℝ))

end Audit.A3835s10
