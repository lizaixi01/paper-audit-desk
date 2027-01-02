import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Basic.Real.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11510s1

open Matrix

/-- Block equations for the data coefficients of the state feedback. -/
def feedbackCoefficients {m n T : ℕ}
    (U : Matrix (Fin m) (Fin T) ℝ) (X : Matrix (Fin n) (Fin T) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (G : Matrix (Fin T) (Fin n) ℝ) : Prop :=
  U * G = K ∧ X * G = 1

-- [REPAIR] SAFE_GENERALIZATION: Theorem 2 (L756-811, L830-838).
-- Allow any collection of state transitions satisfying the state equation
-- and the displayed rank condition (Ud). They include the recorded trajectory.
-- Controllability, observability and persistent excitation need not be
-- assumed once (Ud) holds. The identities include zero dimensional cases.
/-- Every feedback gain admits data coefficients. Any such coefficients
reproduce the closed-loop map and the input at every state. -/
def claim_1 : Prop :=
  ∀ (n m T : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (U : Matrix (Fin m) (Fin T) ℝ) (X₀ X₁ : Matrix (Fin n) (Fin T) ℝ),
    X₁ = A * X₀ + B * U →
    (Matrix.fromRows U X₀).rank = n + m →
    ∀ K : Matrix (Fin m) (Fin n) ℝ,
      (∃ G, feedbackCoefficients U X₀ K G) ∧
      ∀ G, feedbackCoefficients U X₀ K G →
        X₁ * G = A + B * K ∧
        ∀ x : Fin n → ℝ,
          A *ᵥ x + B *ᵥ (K *ᵥ x) = (X₁ * G) *ᵥ x ∧
          K *ᵥ x = (U * G) *ᵥ x

end Audit.A11510s1
