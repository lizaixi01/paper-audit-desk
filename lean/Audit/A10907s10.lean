import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10907s10

open MeasureTheory
open scoped Real

noncomputable def besselJ0 (a : ℝ) : ℝ :=
  (∫ u in (0:ℝ)..π, Real.cos (a * Real.sin u)) / π

noncomputable def besselI0 (a : ℝ) : ℝ :=
  (∫ u in (0:ℝ)..π, Real.exp (a * Real.cos u)) / π

noncomputable def marcumOne (a b : ℝ) : ℝ :=
  ∫ u in Set.Ioi b, u * Real.exp (-(u^2 + a^2) / 2) * besselI0 (a * u)

noncomputable def outage {n : ℕ} (μ : Fin n → ℝ) (x : ℝ) : ℝ :=
  ∫ t in (0:ℝ)..x, Real.exp (-t) * ∏ i : Fin n,
    (1 - marcumOne (Real.sqrt (2 * (μ i)^2 / (1 - (μ i)^2)) * Real.sqrt t)
                   (Real.sqrt (2 / (1 - (μ i)^2)) * Real.sqrt x))

noncomputable def independentMRC (L : ℕ) (x : ℝ) : ℝ :=
  1 - Real.exp (-x) * ∑ k ∈ Finset.range L, (1 / (k.factorial : ℝ)) * x^k

noncomputable def ratioConstant (κ : ℝ) : ℝ :=
  Real.exp (1 / (π * (κ - 1) + 2)) / (2 * κ) *
    Real.sqrt ((κ - 1) * (π * (κ - 1) + 2) / π)

noncomputable def branchFactor (κ x m : ℝ) : ℝ :=
  1 - ratioConstant κ / Real.sqrt |m| * Real.exp (-κ / (1 - m^2) * x)

def claim_1 : Prop :=
  ∀ (n L : ℕ) (W x κ : ℝ), 0 < n → 0 < L → 0 < W → 0 < x → 1 < κ →
    0 < ratioConstant κ → ratioConstant κ < 1/2 →
    ∀ μ : Fin n → ℝ,
    (∀ i, μ i = besselJ0 (2 * π * ((i.val : ℝ) + 1) / (n : ℝ) * W)) →
    (∀ i, 0 < |μ i| ∧ |μ i| < 1 ∧ 0 < branchFactor κ x (μ i)) →
    (∏ i, branchFactor κ x (μ i)) < independentMRC L x / (1 - Real.exp (-x)) →
    outage μ x < independentMRC L x

end Audit.A10907s10
