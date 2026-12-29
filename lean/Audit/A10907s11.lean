import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10907s11

open MeasureTheory
open scoped Real

noncomputable def besselI0 (a : ℝ) : ℝ :=
  (∫ u in (0:ℝ)..π, Real.exp (a * Real.cos u)) / π

noncomputable def riceBelow (a b : ℝ) : ℝ :=
  ∫ u in (0:ℝ)..b, u * Real.exp (-(u^2 + a^2) / 2) * besselI0 (a * u)

noncomputable def outage {n : ℕ} (μ : Fin n → ℝ) (x : ℝ) : ℝ :=
  ∫ t in (0:ℝ)..x, Real.exp (-t) * ∏ i : Fin n,
    (riceBelow (Real.sqrt (2 * (μ i)^2 / (1 - (μ i)^2)) * Real.sqrt t)
                   (Real.sqrt (2 / (1 - (μ i)^2)) * Real.sqrt x))

noncomputable def independentMRC (L : ℕ) (x : ℝ) : ℝ :=
  1 - Real.exp (-x) * ∑ k ∈ Finset.range L, (1 / (k.factorial : ℝ)) * x^k

noncomputable def ratioConstant (κ : ℝ) : ℝ :=
  Real.exp (1 / (π * (κ - 1) + 2)) / (2 * κ) *
    Real.sqrt ((κ - 1) * (π * (κ - 1) + 2) / π)

noncomputable def branchFactor (κ x m : ℝ) : ℝ :=
  1 - ratioConstant κ / Real.sqrt |m| * Real.exp (-κ / (1 - m^2) * x)

def claim_1 : Prop :=
  ∀ (n L : ℕ) (x κ m : ℝ), 0 < n → 0 < L → 0 < x →
    1 < κ → 0 < ratioConstant κ → ratioConstant κ < 1/2 →
    0 < m → m < 1 → ∀ μ : Fin n → ℝ, (∀ i, |μ i| = m) →
    0 < branchFactor κ x m →
    0 < independentMRC L x / (1 - Real.exp (-x)) →
    (n : ℝ) + 1 > Real.log (independentMRC L x / (1 - Real.exp (-x))) /
      Real.log (branchFactor κ x m) + 1 →
    outage μ x < independentMRC L x

end Audit.A10907s11
