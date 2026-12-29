import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10907s12

open MeasureTheory
open scoped Real

noncomputable def besselI0 (a : ℝ) : ℝ :=
  (∫ u in (0:ℝ)..π, Real.exp (a * Real.cos u)) / π

noncomputable def marcumOne (a b : ℝ) : ℝ :=
  ∫ u in Set.Ioi b, u * Real.exp (-(u^2 + a^2) / 2) * besselI0 (a * u)

def claim_1 : Prop :=
  ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c →
    (∫ t in (0:ℝ)..c, Real.exp (-t) * marcumOne (a * Real.sqrt t) b) =
    Real.exp (-(b^2) / (a^2 + 2)) *
      marcumOne (Real.sqrt (c * (a^2 + 2))) (a * b / Real.sqrt (a^2 + 2)) -
    Real.exp (-c) * marcumOne (a * Real.sqrt c) b

end Audit.A10907s12
