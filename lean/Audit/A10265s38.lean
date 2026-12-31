import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10265s38

def IsComplexEigenvalue (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (z : ℂ) : Prop :=
  ∃ v : Fin n → ℂ,
    v ≠ 0 ∧
      Matrix.mulVec (Matrix.map A (fun r : ℝ => (r : ℂ))) v = z • v

def IsSingularValue (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ) : Prop :=
  0 ≤ σ ∧
    ∃ v : Fin n → ℝ,
      v ≠ 0 ∧
        Matrix.mulVec (Matrix.transpose A * A) v = (σ ^ 2) • v

def claim_1 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (A : Matrix (Fin n) (Fin n) ℝ),
    Matrix.transpose A * A = 1 →
      (∀ z : ℂ, IsComplexEigenvalue n A z → ‖z‖ = 1) ∧
      (∀ σ : ℝ, IsSingularValue n A σ → σ = 1)

end Audit.A10265s38
