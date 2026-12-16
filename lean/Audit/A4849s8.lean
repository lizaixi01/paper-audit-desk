import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Combinatorics.SimpleGraph.LapMatrix

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4849s8

/-- The index k starts at zero. Eigenvalues are in nonincreasing order
with multiplicity. At a = 0 the matrix is the adjacency matrix. -/
noncomputable def kth {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (a : ℝ) (k : Fin n) : ℝ :=
  let h : (a • G.degMatrix ℝ + (1 - a) • G.adjMatrix ℝ).IsHermitian :=
    ((G.isHermitian_degMatrix ℝ).smul (IsSelfAdjoint.all a)).add
      ((G.isHermitian_adjMatrix ℝ).smul (IsSelfAdjoint.all (1 - a)))
  h.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm k)

/-- Proposition 10 on page 8 of arXiv 1607.03015v1. -/
def claim_1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (a : ℝ),
    0 ≤ a → a ≤ 1 → ∀ k : Fin n,
      a * G.minDegree + (1 - a) * kth G 0 k ≤ kth G a k ∧
      kth G a k ≤ a * G.maxDegree + (1 - a) * kth G 0 k

end Audit.A4849s8
