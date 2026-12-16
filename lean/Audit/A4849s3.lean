import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4849s3

/-- Equation (1). The antitone list counts multiplicities, with index zero first. -/
noncomputable def kth {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (a : ℝ) (k : Fin n) : ℝ :=
  let h : (a • G.degMatrix ℝ + (1 - a) • G.adjMatrix ℝ).IsHermitian :=
    ((G.isHermitian_degMatrix ℝ).smul (IsSelfAdjoint.all a)).add
      ((G.isHermitian_adjMatrix ℝ).smul (IsSelfAdjoint.all (1 - a)))
  h.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm k)

/-- Proposition 3, page 6. The exceptional index k = 1 in the paper is k.val = 0. -/
def claim_1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (a b : ℝ), a ≤ 1 → b < a → 0 ≤ b →
    ∀ k : Fin n, kth G b k ≤ kth G a k ∧
      (G.Connected → ¬ (k.val = 0 ∧ ∃ d : ℕ, G.IsRegularOfDegree d) →
        kth G b k < kth G a k)

end Audit.A4849s3
