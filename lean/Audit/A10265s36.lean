import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10265s36

noncomputable def gaussianMatrixMeasure (N : ℕ) :
    MeasureTheory.Measure (Fin N × Fin N → ℝ) :=
  MeasureTheory.Measure.pi
    (fun _ =>
      ProbabilityTheory.gaussianReal 0
        (Real.toNNReal ((1 / Real.sqrt (N : ℝ)) ^ 2)))

def colVec {N : ℕ} (v : Fin N → ℝ) : Matrix (Fin N) (Fin 1) ℝ :=
  Matrix.of (fun i _ => v i)

def toSquareMatrix {N : ℕ} (w : Fin N × Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of (fun i j => w (i, j))

def claim_1 : Prop :=
  ∀ (N : ℕ), 0 < N → ∀ (v : Fin N → ℝ),
    MeasureTheory.integral (gaussianMatrixMeasure N)
      (fun w =>
        (Matrix.transpose (colVec v) *
          Matrix.transpose (toSquareMatrix w) *
          toSquareMatrix w *
          colVec v) 0 0) =
    (Matrix.transpose (colVec v) * colVec v) 0 0

end Audit.A10265s36
