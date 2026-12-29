import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10903s10

-- [REPAIR] Generalization: use the exact distance formulas from Appendix D
-- for every vector of principal angles in the stated interval, without fixing ambient dimension.
def claim_1 : Prop :=
  ∀ (r : ℕ) (θ : Fin r → ℝ),
    (∀ i, θ i ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) →
    let d := Real.sqrt (∑ i, (θ i) ^ 2)
    let dc := Real.sqrt (∑ i, (2 * Real.sin (θ i / 2)) ^ 2)
    let dp := Real.sqrt (∑ i, (Real.sin (θ i)) ^ 2)
    (1 / Real.pi) * d ≤ (1 / Real.sqrt 2) * dc ∧
      (1 / Real.sqrt 2) * dc ≤ dp ∧ dp ≤ dc ∧ dc ≤ d

end Audit.A10903s10
