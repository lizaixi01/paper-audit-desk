import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3816s70

noncomputable def vecNorm2 {n : ℕ} (v : Fin n → ℂ) : ℝ :=
  Real.sqrt (∑ i, ‖v i‖ ^ 2)

noncomputable def matForm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (x y : Fin n → ℂ) : ℂ :=
  ∑ i, ∑ j, x i * A i j * y j

noncomputable def specNormMat {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  sSup {r : ℝ | ∃ x y : Fin n → ℂ, x ≠ 0 ∧ y ≠ 0 ∧
    r = ‖matForm A x y‖ / (vecNorm2 x * vecNorm2 y)}

def claim_1 : Prop :=
  ∀ n : ℕ, 0 < n →
    ∀ A : Matrix (Fin n) (Fin n) ℂ, A.det ≠ 0 →
      ∃ X : Matrix (Fin n) (Fin n) ℂ,
        X.det = 0 ∧ X = A⁻¹ ∧
        specNormMat (A - X) = (specNormMat A⁻¹)⁻¹ ∧
        ∀ Y : Matrix (Fin n) (Fin n) ℂ, Y.det = 0 →
          specNormMat (A - Y) ≥ specNormMat (A - X)

end Audit.A3816s70
