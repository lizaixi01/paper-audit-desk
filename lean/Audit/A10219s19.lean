import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10219s19

open scoped BigOperators

noncomputable def vecNormSq {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (x i) ^ 2

noncomputable def matrixSpectralNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sSup {t : ℝ | ∃ x : Fin n → ℝ, vecNormSq x = 1 ∧
    t = Real.sqrt (vecNormSq (fun i : Fin n => ∑ j : Fin n, A i j * x j))}

noncomputable def frobeniusInner {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, A i j * B i j

noncomputable def elementaryMatrix {n : ℕ} (a b : Fin n) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j =>
    (if i = a then (1 : ℝ) else (0 : ℝ)) *
      (if j = b then (1 : ℝ) else (0 : ℝ))

noncomputable def projT {n : ℕ}
    (PU PV A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  PU * A + A * PV - PU * A * PV

noncomputable def projectionCoeff {n : ℕ}
    (PU PV : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n) : ℝ :=
  frobeniusInner (projT PU PV (elementaryMatrix a b))
    (elementaryMatrix a b)

noncomputable def zMatrix {n : ℕ}
    (PU PV X : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ a : Fin n, ∑ b : Fin n,
    (X a b * projectionCoeff PU PV a b) • elementaryMatrix a b

noncomputable def colNormSq {n : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : ℝ :=
  vecNormSq (fun j : Fin n => P j i)

noncomputable def maxColNormSq {n : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sSup (Set.range (fun i : Fin n => colNormSq P i))

noncomputable def coherence {n : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) : ℝ :=
  ((n : ℝ) / (r : ℝ)) * maxColNormSq P

def IsOrthogonalProjectionMatrix {n : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) : Prop :=
  Matrix.transpose P = P ∧ P * P = P ∧ Matrix.trace P = (r : ℝ)

def claim_1 : Prop :=
  ∀ (n r : ℕ), 0 < n → 0 < r →
  ∀ (μ0 : ℝ), 0 < μ0 →
  ∀ (PU PV : Matrix (Fin n) (Fin n) ℝ),
    IsOrthogonalProjectionMatrix PU r →
    IsOrthogonalProjectionMatrix PV r →
    coherence PU r ≤ μ0 →
    coherence PV r ≤ μ0 →
    ∀ (X : Matrix (Fin n) (Fin n) ℝ),
      matrixSpectralNorm (zMatrix PU PV X) ≤
        ((2 * μ0 * (r : ℝ)) / (n : ℝ)) * matrixSpectralNorm X

end Audit.A10219s19
