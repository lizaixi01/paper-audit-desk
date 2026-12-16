import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3766s24

noncomputable def laplaceLaw (lam : ℝ) : MeasureTheory.Measure ℝ :=
  MeasureTheory.volume.withDensity
    (fun x => ENNReal.ofReal ((1 / (2 * lam)) * Real.exp (-|x| / lam)))

def claim_1 : Prop :=
  ∀ (lam : ℝ), 0 < lam →
  ∀ (n : ℕ), 0 < n →
  ∀ (δ : ℝ), 0 < δ →
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ],
  ∀ (X : Fin n → Ω → ℝ), (∀ i, Measurable (X i)) →
  ProbabilityTheory.iIndepFun X μ →
  (∀ i, MeasureTheory.Measure.map (X i) μ = laplaceLaw lam) →
  (μ {ω : Ω | |(∑ i : Fin n, X i ω) / (n : ℝ)| ≥ δ}).toReal
    = Real.exp (-(δ ^ 2 * (n : ℝ)) / (4 * lam ^ 2))

end Audit.A3766s24
