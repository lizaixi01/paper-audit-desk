import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3504s7

open MeasureTheory Set

noncomputable def yNum {Ω : Type*} (Y : Ω → Fin 2) (ω : Ω) : ℝ :=
  ((Y ω).val : ℝ)

noncomputable def condProb {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (E F : Set Ω) : ℝ :=
  (μ (E ∩ F)).toReal / (μ F).toReal

def equalizedOdds {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A Y P : Ω → Fin 2) : Prop :=
  ∀ (p y a a' : Fin 2),
    condProb μ {ω | P ω = p} {ω | A ω = a ∧ Y ω = y} =
      condProb μ {ω | P ω = p} {ω | A ω = a' ∧ Y ω = y}

def equalOpportunity {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A Y P : Ω → Fin 2) : Prop :=
  condProb μ {ω | P ω = 1} {ω | A ω = 0 ∧ Y ω = 1} =
    condProb μ {ω | P ω = 1} {ω | A ω = 1 ∧ Y ω = 1}

noncomputable def expectedLoss {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ℓ : Fin 2 → Fin 2 → ℝ) (Y P : Ω → Fin 2) : ℝ :=
  ∫ ω, ℓ (P ω) (Y ω) ∂μ

def optimalEqualizedOdds {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ℓ : Fin 2 → Fin 2 → ℝ) (A Y Ystar : Ω → Fin 2) : Prop :=
  ∀ Q : Ω → Fin 2, Measurable Q → equalizedOdds μ A Y Q →
    expectedLoss μ ℓ Y Ystar ≤ expectedLoss μ ℓ Y Q

def optimalEqualOpportunity {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ℓ : Fin 2 → Fin 2 → ℝ) (A Y Ystar : Ω → Fin 2) : Prop :=
  ∀ Q : Ω → Fin 2, Measurable Q → equalOpportunity μ A Y Q →
    expectedLoss μ ℓ Y Ystar ≤ expectedLoss μ ℓ Y Q

def derivedFrom {Ω ιX : Type*} [MeasurableSpace Ω] [MeasurableSpace ιX]
    (μ : Measure Ω) (X : Ω → ιX) (R : Ω → ℝ) (A : Ω → Fin 2)
    (P : Ω → Fin 2) : Prop :=
  ∀ (s : Set ιX), MeasurableSet s →
    ∀ (u : Set (ℝ × Fin 2)), MeasurableSet u →
      μ {ω | P ω = 1 ∧ X ω ∈ s ∧ (R ω, A ω) ∈ u} * μ {ω | (R ω, A ω) ∈ u} =
        μ {ω | P ω = 1 ∧ (R ω, A ω) ∈ u} * μ {ω | X ω ∈ s ∧ (R ω, A ω) ∈ u}

def bayesOptimalRegressor {Ω ιX : Type*} [MeasurableSpace Ω] [MeasurableSpace ιX]
    (μ : Measure Ω) (X : Ω → ιX) (A Y : Ω → Fin 2) (Rstar : Ω → ℝ) : Prop :=
  (∀ ω, Rstar ω ∈ Set.Icc (0 : ℝ) 1) ∧
    (∃ r : ιX → Fin 2 → ℝ, Measurable (fun p : ιX × Fin 2 => r p.1 p.2) ∧
      ∀ᵐ ω ∂μ, Rstar ω = r (X ω) (A ω)) ∧
    ∀ (s : Set ιX), MeasurableSet s → ∀ a : Fin 2,
      ∫ ω in {ω | X ω ∈ s ∧ A ω = a}, yNum Y ω ∂μ =
        ∫ ω in {ω | X ω ∈ s ∧ A ω = a}, Rstar ω ∂μ

noncomputable def conditionalKolmogorovDistance {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A Y : Ω → Fin 2) (R R' : Ω → ℝ) : ℝ :=
  sSup {z : ℝ | ∃ (a y : Fin 2) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 ∧
    z = |condProb μ {ω | t < R ω} {ω | A ω = a ∧ Y ω = y} -
      condProb μ {ω | t < R' ω} {ω | A ω = a ∧ Y ω = y}|}

def claim_1 : Prop :=
  ∀ {Ω ιX : Type*} [MeasurableSpace Ω] [MeasurableSpace ιX]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ιX) (A Y : Ω → Fin 2)
    (ℓ : Fin 2 → Fin 2 → ℝ),
    (∃ B : ℝ, ∀ u v : Fin 2, |ℓ u v| ≤ B) →
    ∀ (Rhat Rstar : Ω → ℝ),
      (∀ ω, Rhat ω ∈ Set.Icc (0 : ℝ) 1) →
      bayesOptimalRegressor μ X A Y Rstar →
      (∃ (Ystar Yhat : Ω → Fin 2),
        Measurable Ystar ∧ Measurable Yhat ∧
        optimalEqualizedOdds μ ℓ A Y Ystar ∧
        equalizedOdds μ A Y Ystar ∧
        equalizedOdds μ A Y Yhat ∧
        derivedFrom μ X Rhat A Yhat ∧
        expectedLoss μ ℓ Y Yhat ≤
          expectedLoss μ ℓ Y Ystar +
            2 * Real.sqrt 2 * conditionalKolmogorovDistance μ A Y Rhat Rstar) ∧
      (∃ (Ystar Yhat : Ω → Fin 2),
        Measurable Ystar ∧ Measurable Yhat ∧
        optimalEqualOpportunity μ ℓ A Y Ystar ∧
        equalOpportunity μ A Y Ystar ∧
        equalOpportunity μ A Y Yhat ∧
        derivedFrom μ X Rhat A Yhat ∧
        expectedLoss μ ℓ Y Yhat ≤
          expectedLoss μ ℓ Y Ystar +
            2 * Real.sqrt 2 * conditionalKolmogorovDistance μ A Y Rhat Rstar)

end Audit.A3504s7
