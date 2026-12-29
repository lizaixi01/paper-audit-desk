import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10265s6

noncomputable def rectDiag (m n : ℕ) (s : Fin n → ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  fun i j => if i.val = j.val then s j else 0

def orthogonalSquare (n : ℕ) (Q : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Matrix.transpose Q * Q = 1 ∧ Q * Matrix.transpose Q = 1

def claim_1 : Prop :=
  ∀ (N1 N2 N3 : ℕ), 0 < N1 → 0 < N2 → 0 < N3 →
  ∀ (lr τ : ℝ), 0 < lr → τ = lr⁻¹ →
  ∀ (U : Matrix (Fin N3) (Fin N3) ℝ) (V : Matrix (Fin N1) (Fin N1) ℝ),
    orthogonalSquare N3 U → orthogonalSquare N1 V →
  ∀ (s : Fin N1 → ℝ),
    (∀ α : Fin N1, 0 ≤ s α) →
    (∀ α β : Fin N1, α.val ≤ β.val → s β ≤ s α) →
  ∀ (S31 : Matrix (Fin N3) (Fin N1) ℝ),
    S31 = rectDiag N3 N1 s →
  ∀ (Sigma11 : Matrix (Fin N1) (Fin N1) ℝ)
    (Sigma31 : Matrix (Fin N3) (Fin N1) ℝ),
    Sigma11 = 1 →
    Sigma31 = U * S31 * Matrix.transpose V →
  ∀ (W21 : ℝ → Matrix (Fin N2) (Fin N1) ℝ)
    (W32 : ℝ → Matrix (Fin N3) (Fin N2) ℝ)
    (W21bar : ℝ → Matrix (Fin N2) (Fin N1) ℝ)
    (W32bar : ℝ → Matrix (Fin N3) (Fin N2) ℝ),
    (∀ u : ℝ, W21 u = W21bar u * Matrix.transpose V) →
    (∀ u : ℝ, W32 u = U * W32bar u) →
  ∀ t : ℝ,
    HasDerivAt W21
      (τ⁻¹ • (Matrix.transpose (W32 t) *
        (Sigma31 - W32 t * W21 t * Sigma11))) t →
    HasDerivAt W32
      (τ⁻¹ • ((Sigma31 - W32 t * W21 t * Sigma11) *
        Matrix.transpose (W21 t))) t →
    (HasDerivAt W21bar
      (τ⁻¹ • (Matrix.transpose (W32bar t) *
        (S31 - W32bar t * W21bar t))) t ∧
     HasDerivAt W32bar
      (τ⁻¹ • ((S31 - W32bar t * W21bar t) *
        Matrix.transpose (W21bar t))) t)

end Audit.A10265s6
