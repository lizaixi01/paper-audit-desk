import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3847s2

noncomputable def J_fn (μ : MeasureTheory.Measure ℝ) (m : ℝ) : ℝ :=
  ∫ t : ℝ, |m - t| / |t| ∂μ

def prop1_cond (μ : MeasureTheory.Measure ℝ) : Prop :=
  μ {0} = 0 ∧
  Summable (fun k : ℕ => (k + 1 : ENNReal) * μ (Set.Ioc (1 / ((k + 2 : ℝ))) (1 / ((k + 1 : ℝ))))) ∧
  Summable (fun k : ℕ => (k + 1 : ENNReal) * μ (Set.Ico (-1 / ((k + 1 : ℝ))) (-1 / ((k + 2 : ℝ)))))

def claim_1 : Prop :=
  ∀ (μ : MeasureTheory.Measure ℝ),
  μ Set.univ = 1 →
  prop1_cond μ →
  ConvexOn ℝ Set.univ (J_fn μ) ∧
  ∃ m₀ : ℝ, ∀ m : ℝ, J_fn μ m₀ ≤ J_fn μ m

end Audit.A3847s2
