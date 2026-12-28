import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3450s14

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable def claimExpect {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ℝ) : ℝ :=
  ∫ ω, X ω ∂μ

noncomputable def claimVar {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ℝ) : ℝ :=
  ∫ ω, (X ω - claimExpect μ X) ^ 2 ∂μ

noncomputable def claimSum {Ω : Type} (n : ℕ) (Y : Fin n → Ω → ℝ) : Ω → ℝ :=
  fun ω => ∑ i : Fin n, Y i ω

def claim_1 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n : ℕ) (M t : ℝ) (Y : Fin n → Ω → ℝ),
    0 ≤ t →
    (∀ i : Fin n, Measurable (Y i)) →
    iIndepFun (fun i : Fin n => Y i) μ →
    (∀ (i : Fin n) (ω : Ω), 0 ≤ Y i ω ∧ Y i ω ≤ M) →
    (μ {ω : Ω | t ≤ |claimSum n Y ω - claimExpect μ (claimSum n Y)|}).toReal ≤
      2 * Real.exp (-(t ^ 2) / (2 * ((∑ i : Fin n, claimVar μ (Y i)) + M * t / 3)))

end Audit.A3450s14
