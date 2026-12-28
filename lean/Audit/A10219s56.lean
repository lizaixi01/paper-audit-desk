import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10219s56

open scoped BigOperators ENNReal NNReal

def columnNormSq {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : ℝ :=
  ∑ j : Fin n, (P j i) ^ 2

noncomputable def orthProjection {n r : ℕ}
    (A : Matrix (Fin n) (Fin r) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  A * (A.transpose * A)⁻¹ * A.transpose

noncomputable def gaussianMatrixMeasure (n r : ℕ) :
    MeasureTheory.Measure (Matrix (Fin n) (Fin r) ℝ) :=
  MeasureTheory.Measure.pi fun _ : Fin n =>
    MeasureTheory.Measure.pi fun _ : Fin r =>
      ProbabilityTheory.gaussianReal (0 : ℝ) (1 : NNReal)

noncomputable def stepEpsilon (n : ℕ) : ℝ :=
  (4 : ℝ) * Real.sqrt (Real.log (n : ℝ) / (n : ℝ))

noncomputable def stepSquare (n : ℕ) : ℝ :=
  ((8 : ℝ) * Real.sqrt (2 * Real.log (n : ℝ))) ^ 2

def scaleCondition (n r : ℕ) : Prop :=
  stepEpsilon n * (1 + Real.sqrt ((r : ℝ) / (2 * stepSquare n))) ≤
    (1 : ℝ) / 2

def claim_1 : Prop :=
  ∀ (n r : ℕ), 2 ≤ n → 1 ≤ r → r ≤ n →
    (4 : ℝ) * Real.log (n : ℝ) ≤ (r : ℝ) →
    scaleCondition n r →
    gaussianMatrixMeasure n r
      {A : Matrix (Fin n) (Fin r) ℝ |
        ∃ i : Fin n,
          columnNormSq (orthProjection A) i - (r : ℝ) / (n : ℝ) ≥
            (16 : ℝ) * Real.sqrt ((r : ℝ) * Real.log (n : ℝ)) / (n : ℝ)}
      ≤ (2 : ℝ≥0∞) / (n : ℝ≥0∞) ^ 3

end Audit.A10219s56
