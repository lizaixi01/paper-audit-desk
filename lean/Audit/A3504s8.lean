import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3504s8

def EqualizedOddsProperty {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (A Y P : Ω → ℝ) : Prop :=
  ∀ (a a' y : ℝ) (s : Set ℝ),
    (a = -1 ∨ a = 1) → (a' = -1 ∨ a' = 1) → (y = -1 ∨ y = 1) → MeasurableSet s →
      μ {ω | A ω = a ∧ Y ω = y ∧ P ω ∈ s} * μ {ω | A ω = a' ∧ Y ω = y} =
        μ {ω | A ω = a' ∧ Y ω = y ∧ P ω ∈ s} * μ {ω | A ω = a ∧ Y ω = y}

noncomputable def ThresholdPredictor {Ω : Type} (R : Ω → ℝ) (t : ℝ) : Ω → ℝ :=
  fun ω => if t < R ω then 1 else 0

def OptimalUnconstrainedByThresholding {Ω : Type} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (Y R : Ω → ℝ) : Prop :=
  ∀ ℓ : ℝ → ℝ → ℝ, ∃ t : ℝ, ∀ P : Ω → ℝ, Measurable P →
    (∫ ω, ℓ (ThresholdPredictor R t ω) (Y ω) ∂μ) ≤ ∫ ω, ℓ (P ω) (Y ω) ∂μ

def OptimalEqualizedOddsByThresholding {Ω : Type} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (A Y R : Ω → ℝ) : Prop :=
  ∀ ℓ : ℝ → ℝ → ℝ, ∃ t : ℝ,
    EqualizedOddsProperty μ A Y (ThresholdPredictor R t) ∧
      ∀ P : Ω → ℝ, Measurable P → EqualizedOddsProperty μ A Y P →
        (∫ ω, ℓ (ThresholdPredictor R t ω) (Y ω) ∂μ) ≤ ∫ ω, ℓ (P ω) (Y ω) ∂μ

def ScenarioI {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (A Y X2 : Ω → ℝ) : Prop :=
  Measurable A ∧ Measurable Y ∧ Measurable X2 ∧
    (∀ ω, A ω = -1 ∨ A ω = 1) ∧
    (∀ ω, Y ω = -1 ∨ Y ω = 1) ∧
    μ {ω | A ω = 1} = 1 / 2 ∧
    (∀ (a y : ℝ), (a = -1 ∨ a = 1) → (y = -1 ∨ y = 1) →
      μ {ω | A ω = a ∧ Y ω = y} =
        μ {ω | A ω = a} * ENNReal.ofReal (1 / (1 + Real.exp (-2 * a * y)))) ∧
    (∀ (a y : ℝ) (s : Set ℝ), (a = -1 ∨ a = 1) → (y = -1 ∨ y = 1) → MeasurableSet s →
      μ {ω | A ω = a ∧ Y ω = y ∧ X2 ω ∈ s} =
        μ {ω | A ω = a ∧ Y ω = y} * ProbabilityTheory.gaussianReal y 1 s)

def ScenarioII {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (A Y X3 : Ω → ℝ) : Prop :=
  Measurable A ∧ Measurable Y ∧ Measurable X3 ∧
    (∀ ω, A ω = -1 ∨ A ω = 1) ∧
    (∀ ω, Y ω = -1 ∨ Y ω = 1) ∧
    μ {ω | A ω = 1} = 1 / 2 ∧
    (∀ (a : ℝ) (s : Set ℝ), (a = -1 ∨ a = 1) → MeasurableSet s →
      μ {ω | A ω = a ∧ X3 ω ∈ s} =
        μ {ω | A ω = a} *
          (((ENNReal.ofReal (1 / (1 + Real.exp (-2 * a)))) •
              ProbabilityTheory.gaussianReal (a + 1) 1 +
            (ENNReal.ofReal (1 / (1 + Real.exp (2 * a)))) •
              ProbabilityTheory.gaussianReal (a - 1) 1) s)) ∧
    (∀ (y : ℝ) (s : Set ℝ), (y = -1 ∨ y = 1) → MeasurableSet s →
      μ {ω | Y ω = y ∧ X3 ω ∈ s} =
        ∫⁻ x in s, ENNReal.ofReal (1 / (1 + Real.exp (-2 * y * x)))
          ∂(MeasureTheory.Measure.map X3 μ))

def claim_1 : Prop :=
  ∃ (Ω1 : Type) (m1 : MeasurableSpace Ω1) (μ1 : MeasureTheory.Measure Ω1)
    (A1 Y1 X2 : Ω1 → ℝ) (Ω2 : Type) (m2 : MeasurableSpace Ω2)
    (μ2 : MeasureTheory.Measure Ω2) (A2 Y2 X3 : Ω2 → ℝ),
    @MeasureTheory.IsProbabilityMeasure Ω1 m1 μ1 ∧
      @MeasureTheory.IsProbabilityMeasure Ω2 m2 μ2 ∧
      @ScenarioI Ω1 m1 μ1 A1 Y1 X2 ∧
      @ScenarioII Ω2 m2 μ2 A2 Y2 X3 ∧
      MeasureTheory.Measure.map (fun ω => (Y1 ω, A1 ω, A1 ω + X2 ω, X2 ω)) μ1 =
        MeasureTheory.Measure.map (fun ω => (Y2 ω, A2 ω, X3 ω, X3 ω - A2 ω)) μ2 ∧
      @OptimalUnconstrainedByThresholding Ω1 m1 μ1 Y1 (fun ω => A1 ω + X2 ω) ∧
      @OptimalEqualizedOddsByThresholding Ω1 m1 μ1 A1 Y1 X2 ∧
      @OptimalUnconstrainedByThresholding Ω2 m2 μ2 Y2 X3 ∧
      @OptimalEqualizedOddsByThresholding Ω2 m2 μ2 A2 Y2 (fun ω => X3 ω - A2 ω)

end Audit.A3504s8
