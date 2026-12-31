import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10265s40

def claimMulVec {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (v : Fin N → ℝ) :
    Fin N → ℝ :=
  fun i => ∑ j : Fin N, M i j * v j

def claimPropagate {N : ℕ} : (k : ℕ) →
    (Fin k → Matrix (Fin N) (Fin N) ℝ) → (Fin N → ℝ) → (Fin N → ℝ)
  | 0, _W, v => v
  | k + 1, W, v =>
      claimPropagate k (fun i : Fin k => W (Fin.succ i)) (claimMulVec (W 0) v)

def claimIsOrthogonal {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  Matrix.transpose M * M = 1

noncomputable def claimGaussianEntryMeasure (N : ℕ) :
    MeasureTheory.Measure ℝ :=
  ProbabilityTheory.gaussianReal 0 ((N : NNReal)⁻¹)

noncomputable def claimGaussianMatrixMeasure (N : ℕ) :
    MeasureTheory.Measure (Matrix (Fin N) (Fin N) ℝ) :=
  MeasureTheory.Measure.pi (fun _ : Fin N =>
    MeasureTheory.Measure.pi (fun _ : Fin N =>
      claimGaussianEntryMeasure N))

noncomputable def claimGaussianLayerMeasure (N k : ℕ) :
    MeasureTheory.Measure (Fin k → Matrix (Fin N) (Fin N) ℝ) :=
  MeasureTheory.Measure.pi (fun _ : Fin k => claimGaussianMatrixMeasure N)

def claim_1 : Prop :=
  ∀ (N L : ℕ), 0 < N → 1 ≤ L → ∀ v : Fin N → ℝ,
    (∫ W : Fin (L - 1) → Matrix (Fin N) (Fin N) ℝ,
        ‖claimPropagate (L - 1) W v‖ ^ 2
          ∂(claimGaussianLayerMeasure N (L - 1)) = ‖v‖ ^ 2) ∧
      (∀ W : Fin (L - 1) → Matrix (Fin N) (Fin N) ℝ,
        (∀ i : Fin (L - 1), claimIsOrthogonal (W i)) →
          ‖claimPropagate (L - 1) W v‖ ^ 2 = ‖v‖ ^ 2)

end Audit.A10265s40
