import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10219s16

noncomputable def rademacherSign (b : Bool) : ℝ :=
  if b then 1 else -1

noncomputable def rademacherExpectation (r : ℕ) (f : (Fin r → Bool) → ℝ) : ℝ :=
  (Fintype.card (Fin r → Bool) : ℝ)⁻¹ * ∑ ε : Fin r → Bool, f ε

noncomputable def rademacherSignedSum {m n r : ℕ}
    (X : Fin r → Matrix (Fin m) (Fin n) ℝ) (ε : Fin r → Bool) :
    Matrix (Fin m) (Fin n) ℝ :=
  ∑ i : Fin r, rademacherSign (ε i) • X i

noncomputable def hermitianEigenvalues {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) : Fin n → ℝ :=
  hA.eigenvalues

noncomputable def gramEigenvalues {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) : Fin n → ℝ :=
  hermitianEigenvalues
    (Matrix.conjTranspose A * A)
    (by simp [Matrix.IsHermitian])

noncomputable def leftGramEigenvalues {m n r : ℕ}
    (X : Fin r → Matrix (Fin m) (Fin n) ℝ) : Fin n → ℝ :=
  hermitianEigenvalues
    (∑ i : Fin r, Matrix.conjTranspose (X i) * X i)
    (by unfold Matrix.IsHermitian; rw [Matrix.conjTranspose_sum]; simp)

noncomputable def rightGramEigenvalues {m n r : ℕ}
    (X : Fin r → Matrix (Fin m) (Fin n) ℝ) : Fin m → ℝ :=
  hermitianEigenvalues
    (∑ i : Fin r, X i * Matrix.conjTranspose (X i))
    (by unfold Matrix.IsHermitian; rw [Matrix.conjTranspose_sum]; simp)

noncomputable def eigenSchattenNorm {n : ℕ} (q : ℝ) (eig : Fin n → ℝ) : ℝ :=
  Real.rpow
    (∑ j : Fin n, Real.rpow (eig j) (q / 2))
    (1 / q)

noncomputable def matrixSchattenNorm {m n : ℕ} (q : ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  eigenSchattenNorm q (gramEigenvalues A)

noncomputable def CK : ℝ :=
  Real.rpow 2 (-(1 / 4 : ℝ)) * Real.sqrt (Real.pi / Real.exp 1)

def claim_1 : Prop :=
  ∀ (m n r : ℕ) (q : ℝ), 2 ≤ q →
    ∀ (X : Fin r → Matrix (Fin m) (Fin n) ℝ),
      Real.rpow
        (rademacherExpectation r
          (fun ε : Fin r → Bool =>
            Real.rpow (matrixSchattenNorm q (rademacherSignedSum X ε)) q))
        (1 / q)
      ≤ CK * Real.sqrt q *
        max
          (eigenSchattenNorm q (leftGramEigenvalues X))
          (eigenSchattenNorm q (rightGramEigenvalues X))

end Audit.A10219s16
