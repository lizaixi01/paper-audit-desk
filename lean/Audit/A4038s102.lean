import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Basic.Real.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4038s102

-- Section 7, wide designs (more covariates than observations).
-- Keep both conditions of (1.1). The local linear independence assumption
-- for the ordinary full-column-rank calculation cannot hold when n < m.
def claim_1 : Prop :=
  ∀ (n m : ℕ), 0 < n → n < m → ∀ X : Matrix (Fin n) (Fin m) ℝ,
    (∀ j, (∑ i, X i j) = 0) →
    (∀ j, (∑ i, (X i j)^2) = 1) →
    X.rank = n - 1

end Audit.A4038s102
