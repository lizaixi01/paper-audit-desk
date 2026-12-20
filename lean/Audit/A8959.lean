import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8959

def claim_1 : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P]
    (X : Ω → ℝ), Measurable X → (∀ᵐ ω ∂P, X ω ∈ Set.Icc (0 : ℝ) 1) →
    ∀ l : ℝ,
      ∫ ω, Real.exp (l * X ω) ∂P ≤
        1 - (∫ ω, X ω ∂P) + (∫ ω, X ω ∂P) * Real.exp l

end Audit.A8959
