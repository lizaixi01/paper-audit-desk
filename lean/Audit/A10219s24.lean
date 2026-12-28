import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10219s24

noncomputable def vecNorm {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin n, (x i) ^ 2)

def matVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) : Fin m → ℝ :=
  fun i => ∑ j : Fin n, A i j * x j

noncomputable def spectralNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  sSup { t : ℝ | ∃ x : Fin n → ℝ, vecNorm x = 1 ∧ t = vecNorm (matVec A x) }

noncomputable def rowNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) : ℝ :=
  Real.sqrt (∑ j : Fin n, (A i j) ^ 2)

noncomputable def cNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  sSup { t : ℝ | ∃ i : Fin m, t = rowNorm A i }

def hadamard {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  fun i j => A i j * B i j

noncomputable def nu {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  sInf { t : ℝ |
    ∃ (k : ℕ) (X : Matrix (Fin m) (Fin k) ℝ) (Y : Matrix (Fin n) (Fin k) ℝ),
      (∀ (i : Fin m) (j : Fin n), (∑ l : Fin k, X i l * Y j l) = B i j) ∧
        t = cNorm X * cNorm Y }

def claim_1 : Prop :=
  ∀ (n1 n2 : ℕ), 0 < n1 → 0 < n2 →
    ∀ (A B : Matrix (Fin n1) (Fin n2) ℝ),
      spectralNorm (hadamard A B) ≤ spectralNorm A * nu B

end Audit.A10219s24
