import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3066s3

universe u

noncomputable def positiveRate {Ω : Type u} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (y : Ω → ℝ) : ℝ :=
  (μ {ω | y ω = 1}).toReal

noncomputable def generalizedFalsePositive {Ω : Type u} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (h y : Ω → ℝ) : ℝ :=
  (∫ ω, h ω ∂μ.restrict {ω | y ω = 0}) /
    (μ {ω | y ω = 0}).toReal

noncomputable def generalizedFalseNegative {Ω : Type u} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (h y : Ω → ℝ) : ℝ :=
  (∫ ω, (1 - h ω) ∂μ.restrict {ω | y ω = 1}) /
    (μ {ω | y ω = 1}).toReal

noncomputable def PerfectlyCalibrated {Ω : Type u} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (h y : Ω → ℝ) : Prop :=
  MeasureTheory.condExp (MeasurableSpace.comap h inferInstance) μ y =ᵐ[μ] h

noncomputable def claim_1 : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (h y : Ω → ℝ),
    Measurable h →
    Measurable y →
    (∀ ω, 0 ≤ h ω ∧ h ω ≤ 1) →
    (∀ ω, y ω = 0 ∨ y ω = 1) →
    0 < positiveRate μ y →
    positiveRate μ y < 1 →
    PerfectlyCalibrated μ h y →
    generalizedFalsePositive μ h y =
      ((∫ ω, h ω ∂μ) - (∫ ω, (h ω) ^ 2 ∂μ)) /
        (1 - positiveRate μ y) ∧
    generalizedFalseNegative μ h y =
      ((∫ ω, h ω ∂μ) - (∫ ω, (h ω) ^ 2 ∂μ)) /
        positiveRate μ y

end Audit.A3066s3
