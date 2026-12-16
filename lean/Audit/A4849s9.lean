import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Analysis.Real.Sqrt

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4849s9

/-- The index k starts at zero. Eigenvalues are in nonincreasing order
with multiplicity. At a = 0 the matrix is the adjacency matrix. -/
noncomputable def kth {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (a : ℝ) (k : Fin n) : ℝ :=
  let h : (a • G.degMatrix ℝ + (1 - a) • G.adjMatrix ℝ).IsHermitian :=
    ((G.isHermitian_degMatrix ℝ).smul (IsSelfAdjoint.all a)).add
      ((G.isHermitian_adjMatrix ℝ).smul (IsSelfAdjoint.all (1 - a)))
  h.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm k)

/-- A spanning star with a center c. Its maximum degree is n - 1. -/
def isStar {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ c : Fin n, ∀ i j : Fin n, G.Adj i j ↔ i ≠ j ∧ (i = c ∨ j = c)

/-- Proposition 11 on page 8 of arXiv 1607.03015v1.
Equation (1) permits both endpoints. Connectivity is only imposed on
the equality characterization. -/
def claim_1 : Prop :=
  ∀ (n : ℕ) [NeZero n] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (a : ℝ),
    0 ≤ a → a ≤ 1 →
    let d : ℝ := G.maxDegree
    let b := (a * (d + 1) + Real.sqrt (a^2 * (d + 1)^2 + 4*d*(1 - 2*a))) / 2
    b ≤ kth G a 0 ∧ (G.Connected → (kth G a 0 = b ↔ isStar G))

end Audit.A4849s9
