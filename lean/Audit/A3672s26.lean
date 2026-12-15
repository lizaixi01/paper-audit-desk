import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3672s26

noncomputable def sigmaVal {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (k : ℕ) : ℝ :=
  if h : k < m then
    Real.sqrt ((Matrix.IsHermitian.eigenvalues
      (Matrix.isHermitian_mul_conjTranspose_self A)) ⟨k, h⟩)
  else 0

noncomputable def energy {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) : ℝ :=
  ∑ i : Fin m, Real.sqrt ((Matrix.IsHermitian.eigenvalues
    (Matrix.isHermitian_mul_conjTranspose_self A)) i)

noncomputable def trAAstar {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) : ℝ :=
  (Matrix.trace (A * A.conjTranspose)).re

def NonconstantMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) : Prop :=
  ∃ i j k l, A i j ≠ A k l

def claim_1 : Prop :=
  ∀ (m n : ℕ), 2 ≤ m → 2 ≤ n → ∀ (A : Matrix (Fin m) (Fin n) ℂ),
    NonconstantMatrix A →
    energy A ≥ sigmaVal A 0 + (trAAstar A - (sigmaVal A 0)^2) / (sigmaVal A 1)

end Audit.A3672s26
