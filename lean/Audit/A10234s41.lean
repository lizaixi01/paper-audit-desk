import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10234s41

def vecDot (d : ℕ) (x y : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, x i * y i

noncomputable def euclidNorm (d : ℕ) (x : Fin d → ℝ) : ℝ :=
  Real.sqrt (vecDot d x x)

noncomputable def matrixSqrt (d : ℕ)
    (A : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  @dite (Matrix (Fin d) (Fin d) ℝ)
    (∃ B : Matrix (Fin d) (Fin d) ℝ,
      B.transpose = B ∧ B * B = A ∧
        ∀ x : Fin d → ℝ, 0 ≤ vecDot d x (B.mulVec x))
    (Classical.propDecidable _)
    (fun h => Classical.choose h)
    (fun _ => 0)

noncomputable def sampleMean (n p : ℕ) (X : Matrix (Fin n) (Fin p) ℝ)
    (j : Fin p) : ℝ :=
  (∑ i : Fin n, X i j) / (n : ℝ)

noncomputable def sampleCentered (n p : ℕ) (X : Matrix (Fin n) (Fin p) ℝ)
    (i : Fin n) (j : Fin p) : ℝ :=
  X i j - sampleMean n p X j

noncomputable def sampleCov (n p : ℕ) (X : Matrix (Fin n) (Fin p) ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  fun j k =>
    (∑ i : Fin n,
      sampleCentered n p X i j * sampleCentered n p X i k) / (n : ℝ)

noncomputable def cDim (d : ℕ) : ℝ :=
  Real.rpow Real.pi (((d : ℝ) + 1) / 2) /
    Real.Gamma (((d : ℝ) + 1) / 2)

noncomputable def originalWeight (p q : ℕ)
    (t : Fin p → ℝ) (s : Fin q → ℝ) : ℝ :=
  (cDim p * cDim q *
    euclidNorm p t ^ (1 + p) *
    euclidNorm q s ^ (1 + q))⁻¹

noncomputable def transformedWeight (p q : ℕ)
    (SX : Matrix (Fin p) (Fin p) ℝ)
    (SY : Matrix (Fin q) (Fin q) ℝ)
    (t : Fin p → ℝ) (s : Fin q → ℝ) : ℝ :=
  originalWeight p q
    ((matrixSqrt p SX).mulVec t)
    ((matrixSqrt q SY).mulVec s)

def claim_1 : Prop :=
  ∀ (p q n : ℕ), 0 < p → 0 < q → 0 < n →
  ∀ (X : Matrix (Fin n) (Fin p) ℝ)
    (Y : Matrix (Fin n) (Fin q) ℝ),
  ∀ (t : Fin p → ℝ) (s : Fin q → ℝ),
    transformedWeight p q
      (sampleCov n p X) (sampleCov n q Y) t s =
    (cDim p * cDim q *
      euclidNorm p
        ((matrixSqrt p (sampleCov n p X)).mulVec t) ^ (1 + p) *
      euclidNorm q
        ((matrixSqrt q (sampleCov n q Y)).mulVec s) ^ (1 + q))⁻¹

end Audit.A10234s41
