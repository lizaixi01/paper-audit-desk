import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3450s22

def claim_1 : Prop :=
  ∀ (p α : ℝ) (K Ω : Type) [Fintype K] [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω),
      MeasureTheory.IsProbabilityMeasure μ →
      (V : K → Ω → ℝ) →
      (C : K → ℝ) →
      0 ≤ p →
      p ≤ 1 →
      0 < α →
      α ≤ 1 →
      (∀ y : K, 0 < C y) →
      (∀ y : K, C y ≤ α) →
      (∀ y : K, Measurable (V y)) →
      (∀ y : K, μ {ω : Ω | V y ω = C y} = ENNReal.ofReal p) →
      (∀ y : K, μ {ω : Ω | V y ω = 0} = ENNReal.ofReal (1 - p)) →
      (∀ F : Finset K,
        μ (⋂ y ∈ F, {ω : Ω | V y ω = C y}) =
          ENNReal.ofReal (p ^ F.card)) →
      MeasureTheory.lintegral μ
          (fun ω : Ω => ENNReal.ofReal (∑ y : K, V y ω)) ≤
        ENNReal.ofReal ((3 : ℝ) / 2) →
      MeasureTheory.lintegral μ
          (fun ω : Ω =>
            ENNReal.ofReal (max ((∑ y : K, V y ω) - (2 : ℝ)) (0 : ℝ))) ≤
        ENNReal.ofReal ((14 : ℝ) * α * Real.exp (-1 / ((14 : ℝ) * α)))

end Audit.A3450s22
