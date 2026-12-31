import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10265s32

def isDiagonal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j : Fin n, i ≠ j → A i j = 0

def isNonnegativeDiagonal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  isDiagonal A ∧ ∀ i : Fin n, 0 ≤ A i i

def isOrthogonal {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Matrix.transpose Q * Q = 1

noncomputable def diagonalSquareRoot {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i = j then Real.sqrt (M i i) else 0

def tendsToMatrix {n : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j : Fin n,
    Filter.Tendsto (fun t : ℝ => A t i j) Filter.atTop (nhds (B i j))

def claim_1 : Prop :=
  ∀ (n : ℕ), 0 < n →
  ∀ (Sigma11 Sigma31 Q Lambda : Matrix (Fin n) (Fin n) ℝ),
    Sigma31 = Sigma11 →
    Matrix.det Sigma31 ≠ 0 →
    isOrthogonal Q →
    isNonnegativeDiagonal Lambda →
    Sigma11 = Q * Lambda * Matrix.transpose Q →
    ∀ (M : ℝ → Matrix (Fin n) (Fin n) ℝ),
      (∀ t : ℝ, 0 ≤ t → isNonnegativeDiagonal (M t)) →
      tendsToMatrix M 1 →
      (∀ t : ℝ, 0 ≤ t → M t ≠ 1) →
      ∃ (wa wb : ℝ → Matrix (Fin n) (Fin n) ℝ),
        (∀ t : ℝ, 0 ≤ t → wb t * wa t = Q * M t * Matrix.transpose Q) ∧
        tendsToMatrix (fun t : ℝ => wb t * wa t) (Sigma31 * Sigma31⁻¹) ∧
        (∀ t : ℝ, 0 ≤ t →
          ∃ C : Matrix (Fin n) (Fin n) ℝ,
            Matrix.det C ≠ 0 ∧
            wb t = Q * diagonalSquareRoot (M t) * C⁻¹ ∧
            wa t = C * diagonalSquareRoot (M t) * Matrix.transpose Q) ∧
        (∀ t : ℝ, 0 ≤ t →
          ∀ C : Matrix (Fin n) (Fin n) ℝ,
            Matrix.det C ≠ 0 →
            (Q * diagonalSquareRoot (M t) * C⁻¹) *
              (C * diagonalSquareRoot (M t) * Matrix.transpose Q) =
            Q * M t * Matrix.transpose Q) ∧
        (∀ t : ℝ, 0 ≤ t →
          ∃ R2 : Matrix (Fin n) (Fin n) ℝ,
            isOrthogonal R2 ∧
            wa t = R2 * diagonalSquareRoot (M t) * Matrix.transpose Q)

end Audit.A10265s32
