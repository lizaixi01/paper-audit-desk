import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3672s16

noncomputable def singEnergy {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) : ℝ :=
  ∑ i : Fin m, Real.sqrt ((Matrix.isHermitian_mul_conjTranspose_self A).eigenvalues i)

def claim_1 : Prop :=
  ∀ m n : ℕ, 0 < m → m ≤ n →
    ∀ A : Matrix (Fin m) (Fin n) ℂ, ∀ α : ℝ,
      (∀ i j, 0 ≤ (A i j).re) →
      (∀ i j, (A i j).im = 0) →
      (∀ i j, (A i j).re ≤ α) →
      (∃ i j, (A i j).re = α) →
      singEnergy A ≤ α * (((m : ℝ) + Real.sqrt (m : ℝ)) * Real.sqrt (n : ℝ) / 2)

end Audit.A3672s16
