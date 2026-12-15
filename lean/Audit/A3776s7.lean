import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3776s7

noncomputable def signMeasure (k : ℕ) : MeasureTheory.Measure ℝ :=
  (1 / 2 : ENNReal) •
    (MeasureTheory.Measure.dirac (1 / Real.sqrt (k : ℝ)) +
      MeasureTheory.Measure.dirac (-1 / Real.sqrt (k : ℝ)))

noncomputable def signMatrixMeasure (k d : ℕ) :
    MeasureTheory.Measure (Fin k × Fin d → ℝ) :=
  MeasureTheory.Measure.pi (fun _ => signMeasure k)

def claim_1 : Prop :=
  ∀ (n d k : ℕ) (v : Fin n → EuclideanSpace ℝ (Fin d)) (ε : ℝ),
    0 < ε → (24 * Real.log (n : ℝ) / ε ^ 2 : ℝ) ≤ (k : ℝ) →
    (1 : ℝ) - 1 / (n : ℝ) ≤
      (signMatrixMeasure k d
        {Q : Fin k × Fin d → ℝ |
          ∀ i j : Fin n,
            (1 - ε) * ‖v i - v j‖ ^ 2 ≤
              (∑ a : Fin k, (∑ b : Fin d, Q (a, b) * (v i b - v j b)) ^ 2) ∧
            (∑ a : Fin k, (∑ b : Fin d, Q (a, b) * (v i b - v j b)) ^ 2) ≤
              (1 + ε) * ‖v i - v j‖ ^ 2}).toReal

end Audit.A3776s7
