import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10265s33

noncomputable def halfDiag (n : ℕ) (m : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i => Real.sqrt (m i))

noncomputable def claim_1 : Prop :=
  ∀ (n : ℕ)
    (Q wb wa : Matrix (Fin n) (Fin n) ℝ)
    (m : Fin n → ℝ),
    Matrix.transpose Q * Q = 1 →
    (∀ i, 0 < m i) →
    ((wb * wa = Q * Matrix.diagonal m * Matrix.transpose Q) ↔
      ∃ C : Matrix (Fin n) (Fin n) ℝ,
        Matrix.det C ≠ 0 ∧
        wb = Q * halfDiag n m * C⁻¹ ∧
        wa = C * halfDiag n m * Matrix.transpose Q)

end Audit.A10265s33
