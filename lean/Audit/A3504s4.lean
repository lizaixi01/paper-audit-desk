import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3504s4

def BayesOptimalRegressor {Ω α : Type} [MeasurableSpace Ω] [MeasurableSpace α]
    (μ : MeasureTheory.Measure Ω) (X : Ω → α) (A Y : Ω → Fin 2) (R : Ω → ℝ) : Prop :=
  (∃ r : α × Fin 2 → ℝ, Measurable r ∧ R = fun ω => r (X ω, A ω)) ∧
    ∀ r : α × Fin 2 → ℝ, Measurable r →
      (∫ ω, (((Y ω).val : ℝ) - R ω) ^ 2 ∂μ) ≤
        ∫ ω, (((Y ω).val : ℝ) - r (X ω, A ω)) ^ 2 ∂μ

def ObliviousProperty {Ω : Type} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (Y A : Ω → Fin 2)
    (C : (Ω → Fin 2) → Prop) : Prop :=
  ∀ P Q : Ω → Fin 2,
    μ.map (fun ω => (Y ω, A ω, P ω)) = μ.map (fun ω => (Y ω, A ω, Q ω)) → (C P ↔ C Q)

def claim_1 : Prop :=
  ∀ (Ω α : Type) [MeasurableSpace Ω] [MeasurableSpace α]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (X : Ω → α) (A Y : Ω → Fin 2) (R : Ω → ℝ)
    (ℓ : Fin 2 → Fin 2 → ℝ) (C : (Ω → Fin 2) → Prop),
    BayesOptimalRegressor μ X A Y R → ObliviousProperty μ Y A C →
    ∃ Ystar : Ω → Fin 2,
      (∃ f : ℝ × Fin 2 → Fin 2, Measurable f ∧ Ystar = fun ω => f (R ω, A ω)) ∧
        C Ystar ∧
        ∀ Yhat : Ω → Fin 2,
          (∃ f : α × Fin 2 → Fin 2, Measurable f ∧ Yhat = fun ω => f (X ω, A ω)) →
          C Yhat →
          (∫ ω, ℓ (Ystar ω) (Y ω) ∂μ) ≤ ∫ ω, ℓ (Yhat ω) (Y ω) ∂μ

end Audit.A3504s4
