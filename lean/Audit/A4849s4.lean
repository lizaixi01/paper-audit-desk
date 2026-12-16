import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Analysis.Convex.Function
import Mathlib.Topology.EMetricSpace.Lipschitz

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4849s4

/-- Equation (1). The antitone list counts multiplicities, with index zero first. -/
noncomputable def kth {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (a : ℝ) (k : Fin n) : ℝ :=
  let h : (a • G.degMatrix ℝ + (1 - a) • G.adjMatrix ℝ).IsHermitian :=
    ((G.isHermitian_degMatrix ℝ).smul (IsSelfAdjoint.all a)).add
      ((G.isHermitian_adjMatrix ℝ).smul (IsSelfAdjoint.all (1 - a)))
  h.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm k)

/-- Proposition 4, page 7. The parameter domain is the closed interval in (1). -/
def claim_1 : Prop :=
  ∀ (n : ℕ) [NeZero n] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    (∀ k : Fin n, ∃ K, LipschitzOnWith K (fun a => kth G a k) (Set.Icc 0 1)) ∧
    ConvexOn ℝ (Set.Icc 0 1) (fun a => kth G a 0) ∧
    ConcaveOn ℝ (Set.Icc 0 1) (fun a => kth G a (Fin.rev 0))

end Audit.A4849s4
