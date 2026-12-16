import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3847s2

noncomputable def mapeTerm (m t : ℝ) : ENNReal :=
  if t = 0 then (if m = 0 then 1 else ⊤) else ENNReal.ofReal (|m - t| / |t|)

noncomputable def Jfunc {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (T : Ω → ℝ) (m : ℝ) : ℝ :=
  (∫⁻ ω, mapeTerm m (T ω) ∂μ).toReal

def mapeFiniteConditions {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (T : Ω → ℝ) : Prop :=
  μ {ω : Ω | T ω = 0} = 0 ∧
  (∑' k : ℕ, if 1 ≤ k then (k : ENNReal) * μ (T ⁻¹' Set.Ioc (1 / ((k : ℝ) + 1)) (1 / (k : ℝ))) else 0) < ⊤ ∧
  (∑' k : ℕ, if 1 ≤ k then (k : ENNReal) * μ (T ⁻¹' Set.Ico (-(1 / (k : ℝ))) (-(1 / ((k : ℝ) + 1)))) else 0) < ⊤

def claim_1 : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ] (T : Ω → ℝ),
    Measurable T →
    mapeFiniteConditions μ T →
    ConvexOn ℝ Set.univ (Jfunc μ T) ∧
    ∃ m₀ : ℝ, ∀ m : ℝ, Jfunc μ T m₀ ≤ Jfunc μ T m

end Audit.A3847s2
