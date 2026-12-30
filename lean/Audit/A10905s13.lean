import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10905s13

open scoped BigOperators
abbrev Blocks (d : ℕ) := EuclideanSpace ℝ (Fin d × Fin d)

noncomputable def unitConstraint {d : ℕ} (i : Fin d) (U : Blocks d) : ℝ :=
  (∑ k : Fin d, U (i,k) ^ 2) - 1

noncomputable def objective {d : ℕ} (U : Blocks d) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d,
    if i = j then 0 else ∑ k : Fin d, (U (i,k) * U (j,k)) ^ 2

def claim_1 : Prop :=
  ∃ (C : ℝ) (q : ℕ), 0 < C ∧ ∀ d : ℕ, 0 < d → ∀ U : Blocks d,
    (∀ i : Fin d, unitConstraint i U = 0) →
    |objective U| ≤ C * (d : ℝ)^q ∧
    ∀ p : ℕ, 1 ≤ p → p ≤ 3 →
      ‖iteratedFDeriv ℝ p objective U‖ ≤ C * (d : ℝ)^q ∧
        ∀ i : Fin d, ‖iteratedFDeriv ℝ p (unitConstraint i) U‖ ≤ 2

end Audit.A10905s13
