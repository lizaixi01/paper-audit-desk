import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3672s16

open Matrix Finset

noncomputable def maxEntry {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ := by
  classical
  exact if h : (Finset.univ.image (fun ij : Fin m × Fin n => A ij.1 ij.2)).Nonempty then
    (Finset.univ.image (fun ij : Fin m × Fin n => A ij.1 ij.2)).max' h
  else 0

noncomputable def matrixEnergy {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  let hA : (A * A.transpose).IsHermitian := by
    ext i j
    simp [Matrix.IsHermitian, Matrix.conjTranspose_apply, Matrix.mul_apply, mul_comm]
  (Finset.univ : Finset (Fin m)).sum (fun i => Real.sqrt (hA.eigenvalues i))

def isNonnegative {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ i j, 0 ≤ A i j

def claim_1 : Prop :=
  ∀ (m n : ℕ), m ≤ n →
  ∀ (A : Matrix (Fin m) (Fin n) ℝ),
  isNonnegative A →
  matrixEnergy A ≤ maxEntry A * ((m : ℝ) + Real.sqrt (m : ℝ)) * Real.sqrt (n : ℝ) / 2

end Audit.A3672s16
