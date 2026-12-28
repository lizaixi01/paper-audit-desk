import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10219s60

open scoped BigOperators

noncomputable def frobNorm {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (X i j) ^ 2)

def colMatrix {n r : ℕ} (u : Fin r → Fin n → ℝ) : Matrix (Fin n) (Fin r) ℝ :=
  Matrix.of (fun i k => u k i)

def projU {n r : ℕ} (u : Fin r → Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  colMatrix u * Matrix.transpose (colMatrix u)

def projV {n r : ℕ} (v : Fin r → Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  colMatrix v * Matrix.transpose (colMatrix v)

def eMatrix {n1 n2 r : ℕ}
    (u : Fin r → Fin n1 → ℝ) (v : Fin r → Fin n2 → ℝ) :
    Matrix (Fin n1) (Fin n2) ℝ :=
  colMatrix u * Matrix.transpose (colMatrix v)

def pT {n1 n2 r : ℕ}
    (u : Fin r → Fin n1 → ℝ) (v : Fin r → Fin n2 → ℝ)
    (X : Matrix (Fin n1) (Fin n2) ℝ) : Matrix (Fin n1) (Fin n2) ℝ :=
  (projU u * X + X * projV v) - projU u * X * projV v

def pOmega {n1 n2 : ℕ} (Ω : Finset (Fin n1 × Fin n2))
    (X : Matrix (Fin n1) (Fin n2) ℝ) : Matrix (Fin n1) (Fin n2) ℝ :=
  Matrix.of (fun i j => if (i, j) ∈ Ω then X i j else 0)

def orthonormalFamily {n r : ℕ} (u : Fin r → Fin n → ℝ) : Prop :=
  Matrix.transpose (colMatrix u) * colMatrix u =
    (1 : Matrix (Fin r) (Fin r) ℝ)

def isLeastSquaresSolution {n1 n2 r : ℕ}
    (u : Fin r → Fin n1 → ℝ) (v : Fin r → Fin n2 → ℝ)
    (Ω : Finset (Fin n1 × Fin n2))
    (Y : Matrix (Fin n1) (Fin n2) ℝ) : Prop :=
  pT u v (pOmega Ω Y) = eMatrix u v ∧
  ∀ X : Matrix (Fin n1) (Fin n2) ℝ,
    pT u v (pOmega Ω X) = eMatrix u v → frobNorm Y ≤ frobNorm X

def claim_1 : Prop :=
  ∀ (n1 n2 r : ℕ)
    (u : Fin r → Fin n1 → ℝ)
    (v : Fin r → Fin n2 → ℝ)
    (Ω : Finset (Fin n1 × Fin n2))
    (Y : Matrix (Fin n1) (Fin n2) ℝ),
    0 < n1 →
    0 < n2 →
    r ≤ n1 →
    r ≤ n2 →
    orthonormalFamily u →
    orthonormalFamily v →
    isLeastSquaresSolution u v Ω Y →
    Y = pOmega Ω Y ∧ pT u v Y = eMatrix u v

end Audit.A10219s60
