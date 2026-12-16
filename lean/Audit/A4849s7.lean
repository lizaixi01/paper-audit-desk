import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Combinatorics.SimpleGraph.LapMatrix

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4849s7

/-- Equation (1). The antitone list counts multiplicities, with index zero first. -/
noncomputable def kth {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (a : ℝ) (k : Fin n) : ℝ :=
  let h : (a • G.degMatrix ℝ + (1 - a) • G.adjMatrix ℝ).IsHermitian :=
    ((G.isHermitian_degMatrix ℝ).smul (IsSelfAdjoint.all a)).add
      ((G.isHermitian_adjMatrix ℝ).smul (IsSelfAdjoint.all (1 - a)))
  h.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm k)

/-- Proposition 9, page 8. A permutation lists vertices in nonincreasing
degree order, so repeated degrees contribute once for each vertex. -/
def claim_1 : Prop :=
  ∀ (n : ℕ) [NeZero n] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (a : ℝ), a ∈ Set.Icc (0 : ℝ) 1 →
    (∀ π : Equiv.Perm (Fin n), Antitone (fun i => G.degree (π i)) →
      ∀ k : Fin n, kth G a k ≤ (G.degree (π k) : ℝ)) ∧
    kth G a 0 ≤ (G.maxDegree : ℝ)

end Audit.A4849s7
