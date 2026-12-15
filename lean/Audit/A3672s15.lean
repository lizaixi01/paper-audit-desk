import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3672s15

noncomputable def gramHermitian {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.IsHermitian (A * Matrix.transpose A) := by
  ext i j
  simp [Matrix.mul_apply, mul_comm]

noncomputable def energyMat {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin m, Real.sqrt ((gramHermitian A).eigenvalues i)

noncomputable def entryNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, A i j

def claim_1 : Prop :=
  ∀ (m n : ℕ) (hm : 0 < m) (hmn : m ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) (α : ℝ),
    (∀ i : Fin m, ∀ j : Fin n, 0 ≤ A i j) →
    (∀ i : Fin m, ∀ j : Fin n, A i j ≤ α) →
    (∃ i : Fin m, ∃ j : Fin n, A i j = α) →
    entryNorm A < (n : ℝ) * α →
    energyMat A ≤ Real.sqrt ((m : ℝ) * (A * Matrix.transpose A).trace) ∧
    Real.sqrt ((m : ℝ) * (A * Matrix.transpose A).trace) ≤
      Real.sqrt ((m : ℝ) * α * entryNorm A) ∧
    Real.sqrt ((m : ℝ) * α * entryNorm A) ≤
      Real.sqrt ((m : ℝ) * (n : ℝ)) * α ∧
    Real.sqrt ((m : ℝ) * (n : ℝ)) * α ≤
      α * (((m : ℝ) + Real.sqrt (m : ℝ)) * Real.sqrt (n : ℝ)) / 2

end Audit.A3672s15
