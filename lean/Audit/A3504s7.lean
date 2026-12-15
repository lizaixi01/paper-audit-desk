import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3504s7

noncomputable def condProb {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (E F : Set Ω) : ℝ :=
  (μ (E ∩ F)).toReal / (μ F).toReal

def eqOdds {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (Yp A Y : Ω → Fin 2) : Prop :=
  ∀ a a' y : Fin 2,
    condProb μ (Yp ⁻¹' {1}) (A ⁻¹' {a} ∩ Y ⁻¹' {y}) =
      condProb μ (Yp ⁻¹' {1}) (A ⁻¹' {a'} ∩ Y ⁻¹' {y})

def eqOpp {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (Yp A Y : Ω → Fin 2) : Prop :=
  ∀ a a' : Fin 2,
    condProb μ (Yp ⁻¹' {1}) (A ⁻¹' {a} ∩ Y ⁻¹' {1}) =
      condProb μ (Yp ⁻¹' {1}) (A ⁻¹' {a'} ∩ Y ⁻¹' {1})

noncomputable def expLoss {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (ℓ : Fin 2 × Fin 2 → ℝ)
    (Yp Y : Ω → Fin 2) : ℝ :=
  ∫ ω, ℓ (Yp ω, Y ω) ∂μ

def optimalEqOdds {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (ℓ : Fin 2 × Fin 2 → ℝ)
    (Yp A Y : Ω → Fin 2) : Prop :=
  eqOdds μ Yp A Y ∧ ∀ Z : Ω → Fin 2, Measurable Z → eqOdds μ Z A Y →
    expLoss μ ℓ Yp Y ≤ expLoss μ ℓ Z Y

def optimalEqOpp {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (ℓ : Fin 2 × Fin 2 → ℝ)
    (Yp A Y : Ω → Fin 2) : Prop :=
  eqOpp μ Yp A Y ∧ ∀ Z : Ω → Fin 2, Measurable Z → eqOpp μ Z A Y →
    expLoss μ ℓ Yp Y ≤ expLoss μ ℓ Z Y

def derivedFrom {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (Yt : Ω → Fin 2)
    (R : Ω → ℝ) (A : Ω → Fin 2) : Prop :=
  ∃ p : ℝ → Fin 2 → Fin 2 → ℝ,
    (∀ b : Fin 2, Measurable (fun ra : ℝ × Fin 2 => p ra.1 ra.2 b)) ∧
    (∀ r : ℝ, ∀ a b : Fin 2, p r a b ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ r : ℝ, ∀ a : Fin 2, ∑ b : Fin 2, p r a b = 1) ∧
    ∀ s : Set ℝ, MeasurableSet s → ∀ a b : Fin 2,
      μ {ω | R ω ∈ s ∧ A ω = a ∧ Yt ω = b} =
        ∫⁻ ω in {ω | R ω ∈ s ∧ A ω = a}, ENNReal.ofReal (p (R ω) (A ω) b) ∂μ

noncomputable def kolmogorovDist {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (R R' : Ω → ℝ) (A Y : Ω → Fin 2) : ℝ :=
  ⨆ a : Fin 2, ⨆ y : Fin 2, ⨆ t : {t : ℝ // t ∈ Set.Icc (0 : ℝ) 1},
    |condProb μ {ω | R ω > t.val} {ω | A ω = a ∧ Y ω = y} -
      condProb μ {ω | R' ω > t.val} {ω | A ω = a ∧ Y ω = y}|

def bayesOptimalRegressor {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (Y : Ω → Fin 2) (R : Ω → ℝ) : Prop :=
  Measurable R ∧ (∀ ω, R ω ∈ Set.Icc (0 : ℝ) 1) ∧
    ∀ r : Ω → ℝ, Measurable r →
      MeasureTheory.Integrable (fun ω => (((Y ω).val : ℝ) - r ω) ^ 2) μ →
      MeasureTheory.Integrable (fun ω => (((Y ω).val : ℝ) - R ω) ^ 2) μ ∧
      (∫ ω, (((Y ω).val : ℝ) - R ω) ^ 2 ∂μ) ≤ ∫ ω, (((Y ω).val : ℝ) - r ω) ^ 2 ∂μ

def claim_1 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (α : Type) [MeasurableSpace α] (X : Ω → α)
    (Y A Yhat : Ω → Fin 2) (ℓ : Fin 2 × Fin 2 → ℝ)
    (Rhat Rstar : Ω → ℝ),
    Measurable X → Measurable Y → Measurable A → Measurable Rhat → Measurable Rstar →
    (∀ ω, Rhat ω ∈ Set.Icc (0 : ℝ) 1) →
    bayesOptimalRegressor μ Y Rstar →
    (∃ M : ℝ, ∀ p : Fin 2 × Fin 2, |ℓ p| ≤ M) →
    (∃ Ystar Yp : Ω → Fin 2, Measurable Ystar ∧ Measurable Yp ∧
      optimalEqOdds μ ℓ Ystar A Y ∧ eqOdds μ Yp A Y ∧ derivedFrom μ Yp Rhat A ∧
      expLoss μ ℓ Yp Y ≤ expLoss μ ℓ Ystar Y +
        2 * Real.sqrt 2 * kolmogorovDist μ Rhat Rstar A Y) ∧
    (∃ Ystar Yp : Ω → Fin 2, Measurable Ystar ∧ Measurable Yp ∧
      optimalEqOpp μ ℓ Ystar A Y ∧ eqOpp μ Yp A Y ∧ derivedFrom μ Yp Rhat A ∧
      expLoss μ ℓ Yp Y ≤ expLoss μ ℓ Ystar Y +
        2 * Real.sqrt 2 * kolmogorovDist μ Rhat Rstar A Y)

end Audit.A3504s7
