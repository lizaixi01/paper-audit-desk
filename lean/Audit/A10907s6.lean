import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.Real.Lemmas

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10907s6

open MeasureTheory Filter
open scoped Real Topology

noncomputable def besselI0 (a : ℝ) : ℝ :=
  (∫ u in (0:ℝ)..π, Real.exp (a * Real.cos u)) / π

noncomputable def marcumOne (a b : ℝ) : ℝ :=
  ∫ u in Set.Ioi b, u * Real.exp (-(u^2 + a^2) / 2) * besselI0 (a * u)

def claim_1 : Prop :=
  Tendsto (fun a : ℝ => marcumOne a a) atTop (𝓝 (1 / 2 : ℝ))

end Audit.A10907s6
