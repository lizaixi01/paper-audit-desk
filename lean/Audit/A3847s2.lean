import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3847s2

open MeasureTheory Set

noncomputable def J (μ : Measure ℝ) (m : ℝ) : ℝ := ∫ t, |m - t| / |t| ∂μ

def mape_finite_conditions (μ : Measure ℝ) : Prop :=
  μ {0} = 0 ∧
  Summable (fun k : ℕ => ((k + 1 : ℝ)) * (μ (Ioc (1 / ((k : ℝ) + 2)) (1 / ((k : ℝ) + 1)))).toReal) ∧
  Summable (fun k : ℕ => ((k + 1 : ℝ)) * (μ (Ico (-1 / ((k : ℝ) + 1)) (-1 / ((k : ℝ) + 2)))).toReal)

def claim_1 : Prop :=
  ∀ (μ : Measure ℝ), μ univ = 1 → mape_finite_conditions μ →
    ConvexOn ℝ univ (fun m : ℝ => J μ m) ∧
    ∃ m₀, ∀ m, J μ m₀ ≤ J μ m

end Audit.A3847s2
