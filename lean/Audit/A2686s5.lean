import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2686s5

def claim_1 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω),
    MeasureTheory.IsProbabilityMeasure μ →
    ∀ (k : ℕ), 0 < k →
    ∀ (lam : ℝ), 0 ≤ lam →
    ∀ (c : Fin k → ℝ), (∀ i : Fin k, 0 < c i) →
    ∀ (Z : Fin (k + 1) → Ω → ℝ),
    ∀ (𝒜 : MeasureTheory.Filtration (Fin (k + 1)) (inferInstance : MeasurableSpace Ω)),
      MeasureTheory.Martingale Z 𝒜 μ →
      (∀ ω : Ω, Z (0 : Fin (k + 1)) ω = ∫ x : Ω, Z (Fin.last k) x ∂μ) →
      (∀ (i : Fin k) (ω : Ω), |Z i.succ ω - Z i.castSucc ω| ≤ c i) →
      μ {ω : Ω | Z (Fin.last k) ω - Z (0 : Fin (k + 1)) ω ≤ -lam} ≤
        ENNReal.ofReal (Real.exp (-(2 * lam ^ 2) / ∑ i : Fin k, (c i) ^ 2))

end Audit.A2686s5
