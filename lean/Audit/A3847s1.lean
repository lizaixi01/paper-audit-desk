import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3847s1

noncomputable def mapeLoss (m t : ℝ) : ENNReal :=
  if t = 0 then (if m = 0 then 1 else ⊤) else ENNReal.ofReal (|m - t| / |t|)

noncomputable def Jfun (Ω : Type) [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (T : Ω → ℝ) (m : ℝ) : ENNReal :=
  ∫⁻ ω, mapeLoss m (T ω) ∂μ

noncomputable def condPos (Ω : Type) [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (T : Ω → ℝ) : Prop :=
  (∑' k : ℕ, ((k + 1 : ℕ) : ENNReal) *
    μ (T ⁻¹' Set.Ioc (1 / ((k : ℝ) + 2)) (1 / ((k : ℝ) + 1)))) < ⊤

noncomputable def condNeg (Ω : Type) [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (T : Ω → ℝ) : Prop :=
  (∑' k : ℕ, ((k + 1 : ℕ) : ENNReal) *
    μ (T ⁻¹' Set.Ico (-1 / ((k : ℝ) + 1)) (-1 / ((k : ℝ) + 2)))) < ⊤

def claim_1 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] (T : Ω → ℝ) (_hT : Measurable T),
    ((∀ m : ℝ, Jfun Ω μ T m < ⊤) ↔
      (μ {ω | T ω = 0} = 0 ∧ condPos Ω μ T ∧ condNeg Ω μ T)) ∧
    ((μ {ω | T ω = 0} ≠ 0 ∨ ¬ condPos Ω μ T ∨ ¬ condNeg Ω μ T) →
      ∀ m : ℝ, m ≠ 0 → Jfun Ω μ T m = ⊤)

end Audit.A3847s1
