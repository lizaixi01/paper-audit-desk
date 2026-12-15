import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3504s8

open MeasureTheory
noncomputable def thresholdPredictor {Ω : Type*} (R : Ω → ℝ) (t : ℝ) : Ω → ℝ :=
  fun ω => if t < R ω then 1 else 0
noncomputable def expectedLoss {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (ℓ : ℝ → ℝ → ℝ) (Y P : Ω → ℝ) : ℝ :=
  ∫ ω, ℓ (P ω) (Y ω) ∂μ
def binaryPredictor {Ω : Type*} (P : Ω → ℝ) : Prop :=
  ∀ ω, P ω = 0 ∨ P ω = 1
def equalizedOdds {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Y A P : Ω → ℝ) : Prop :=
  ∀ a y : ℝ, (a = 1 ∨ a = -1) → (y = 1 ∨ y = -1) → ∀ s : Set ℝ, MeasurableSet s →
    μ {ω | P ω ∈ s ∧ Y ω = y ∧ A ω = a} * μ {ω | Y ω = y} =
      μ {ω | P ω ∈ s ∧ Y ω = y} * μ {ω | Y ω = y ∧ A ω = a}
def claim_1 : Prop :=
  ∀ {ΩI ΩII : Type*} [MeasurableSpace ΩI] [MeasurableSpace ΩII]
    (μI : Measure ΩI) [IsProbabilityMeasure μI] (μII : Measure ΩII) [IsProbabilityMeasure μII]
    (AI YI X1I X2I : ΩI → ℝ) (AII YII X3II : ΩII → ℝ),
    Measurable AI → Measurable YI → Measurable X1I → Measurable X2I →
    Measurable AII → Measurable YII → Measurable X3II →
    (∀ ω, AI ω = 1 ∨ AI ω = -1) → (∀ ω, YI ω = 1 ∨ YI ω = -1) →
    (∀ ω, AII ω = 1 ∨ AII ω = -1) → (∀ ω, YII ω = 1 ∨ YII ω = -1) →
    μI {ω | AI ω = 1} = 1 / 2 →
    (∀ ω, X1I ω = AI ω) →
    (∀ a y : ℝ, (a = 1 ∨ a = -1) → (y = 1 ∨ y = -1) →
      μI {ω | YI ω = y ∧ AI ω = a} =
        ENNReal.ofReal (1 / (1 + Real.exp (-2 * a * y))) * μI {ω | AI ω = a}) →
    (∀ y : ℝ, (y = 1 ∨ y = -1) → ∀ s : Set ℝ, MeasurableSet s →
      μI {ω | YI ω = y ∧ X2I ω ∈ s} =
        μI {ω | YI ω = y} * ProbabilityTheory.gaussianReal y 1 s) →
    μII {ω | AII ω = 1} = 1 / 2 →
    (∀ a : ℝ, (a = 1 ∨ a = -1) → ∀ s : Set ℝ, MeasurableSet s →
      μII {ω | AII ω = a ∧ X3II ω ∈ s} =
        μII {ω | AII ω = a} *
          (ENNReal.ofReal (1 / (1 + Real.exp (-2 * a))) * ProbabilityTheory.gaussianReal (a + 1) 1 s +
            ENNReal.ofReal (1 / (1 + Real.exp (2 * a))) * ProbabilityTheory.gaussianReal (a - 1) 1 s)) →
    (∀ y : ℝ, (y = 1 ∨ y = -1) → ∀ s : Set ℝ, MeasurableSet s →
      μII {ω | X3II ω ∈ s ∧ YII ω = y} =
        ∫⁻ ω in {ω | X3II ω ∈ s}, ENNReal.ofReal (1 / (1 + Real.exp (-2 * y * X3II ω))) ∂μII) →
    Measure.map (fun ω => (YI ω, AI ω, AI ω + X2I ω, X2I ω)) μI =
      Measure.map (fun ω => (YII ω, AII ω, X3II ω, X3II ω - AII ω)) μII ∧
    (∀ ℓ : ℝ → ℝ → ℝ, ∃ t : ℝ, ∀ P : ΩI → ℝ, binaryPredictor P →
      expectedLoss μI ℓ YI (thresholdPredictor (fun ω => AI ω + X2I ω) t) ≤ expectedLoss μI ℓ YI P) ∧
    (∀ ℓ : ℝ → ℝ → ℝ, ∃ t : ℝ, ∀ P : ΩII → ℝ, binaryPredictor P →
      expectedLoss μII ℓ YII (thresholdPredictor X3II t) ≤ expectedLoss μII ℓ YII P) ∧
    (∀ ℓ : ℝ → ℝ → ℝ, ∃ t : ℝ,
      equalizedOdds μI YI AI (thresholdPredictor X2I t) ∧
      ∀ P : ΩI → ℝ, binaryPredictor P → equalizedOdds μI YI AI P →
        expectedLoss μI ℓ YI (thresholdPredictor X2I t) ≤ expectedLoss μI ℓ YI P) ∧
    (∀ ℓ : ℝ → ℝ → ℝ, ∃ t : ℝ,
      equalizedOdds μII YII AII (thresholdPredictor (fun ω => X3II ω - AII ω) t) ∧
      ∀ P : ΩII → ℝ, binaryPredictor P → equalizedOdds μII YII AII P →
        expectedLoss μII ℓ YII (thresholdPredictor (fun ω => X3II ω - AII ω) t) ≤ expectedLoss μII ℓ YII P)

end Audit.A3504s8
