import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Pi

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10907s7

open MeasureTheory ProbabilityTheory

noncomputable def ordinaryZero (x : ℝ) : ℝ :=
  ∑' m : ℕ, (-1 : ℝ) ^ m * (x / 2) ^ (2 * m) / (m.factorial : ℝ) ^ 2

noncomputable def portCoeff {n : ℕ} (W : ℝ) (i : Fin (n+2)) : ℝ :=
  if i = 0 then 0
  else ordinaryZero (2 * Real.pi * (i.val : ℝ) / ((n : ℝ) + 1) * W)

noncomputable def besselI0 (a : ℝ) : ℝ :=
  (∫ u in (0:ℝ)..Real.pi, Real.exp (a * Real.cos u)) / Real.pi

noncomputable def marcumOne (a b : ℝ) : ℝ :=
  ∫ u in Set.Ioi b, u * Real.exp (-(u^2 + a^2) / 2) * besselI0 (a * u)


noncomputable def portTail (m x t : ℝ) : ℝ :=
  marcumOne (Real.sqrt (2 * m^2 / (1 - m^2)) * Real.sqrt t)
    (Real.sqrt (2 / (1 - m^2)) * Real.sqrt x)

noncomputable def risk {k : ℕ} (μ : Fin k → ℝ) (x : ℝ) : ℝ :=
  ∫ t in (0:ℝ)..x, Real.exp (-t) * ∏ i : Fin k, (1 - portTail (μ i) x t)

def claim_1 : Prop :=
  ∀ (n : ℕ) (W x : ℝ), 0 < W → 0 ≤ x →
    let μ : Fin (n+1) → ℝ := fun j => portCoeff (n := n) W j.succ
    let prevPorts : Fin n → ℝ := fun i => μ i.castSucc
    risk prevPorts x - risk μ x =
      ∫ t in (0:ℝ)..x, Real.exp (-t) * portTail (μ (Fin.last n)) x t *
        ∏ i : Fin n, (1 - portTail (prevPorts i) x t)

end Audit.A10907s7
