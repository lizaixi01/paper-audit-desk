import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3766s12

open MeasureTheory
open scoped BigOperators

noncomputable def laplaceDensity (scale x : ℝ) : ℝ :=
  (2 * scale)⁻¹ * Real.exp (-|x| / scale)

noncomputable def laplaceMeasure (scale : ℝ) : Measure ℝ :=
  Measure.withDensity volume
    (fun x => ENNReal.ofReal (laplaceDensity scale x))

noncomputable def sqLocalAverage
    {D : Type*} [MeasurableSpace D]
    (g : D → ℝ) (scale : ℝ) (n : ℕ) (sample : Fin n → D × ℝ) : ℝ :=
  (∑ i : Fin n, (g (sample i).1 + (sample i).2)) / (n : ℝ)

noncomputable def sqLocalOutput
    {D : Type*} [MeasurableSpace D]
    (mu : Measure D) (g : D → ℝ) (scale : ℝ) (n : ℕ) : Measure ℝ :=
  Measure.map (sqLocalAverage g scale n)
    (Measure.pi fun _ : Fin n => mu.prod (laplaceMeasure scale))

def claim_1 : Prop :=
  ∀ (D : Type*) [MeasurableSpace D]
    (mu : Measure D) [IsProbabilityMeasure mu]
    (g : D → ℝ) (b eps tau beta : ℝ) (n : ℕ),
    0 < eps → 0 < tau → 0 < b → 0 < beta → beta < 1 →
    Measurable g →
    (∀ u, |g u| ≤ b) →
    (∃ C : ℝ, 0 < C ∧ ∀ c : ℝ, C ≤ c →
      (n : ℝ) ≥ c *
        ((Real.logb 2 (1 / beta) * b ^ 2) / (eps ^ 2 * tau ^ 2))) →
    1 - beta ≤
      (sqLocalOutput mu g (2 * b / eps) n
        {x | |x - ∫ u, g u ∂mu| ≤ tau}).toReal

end Audit.A3766s12
