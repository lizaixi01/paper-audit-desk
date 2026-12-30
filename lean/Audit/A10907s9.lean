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
namespace Audit.A10907s9

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

noncomputable def ordinaryZero (x : ℝ) : ℝ :=
  ∑' m : ℕ, (-1 : ℝ) ^ m * (x / 2) ^ (2 * m) / (m.factorial : ℝ) ^ 2

noncomputable def portCoeff {n : ℕ} (W : ℝ) (i : Fin (n+2)) : ℝ :=
  if i = 0 then 0
  else ordinaryZero (2 * Real.pi * (i.val : ℝ) / ((n : ℝ) + 1) * W)

noncomputable def sampleLaw (n : ℕ) : Measure (Fin (n+2) → ℝ × ℝ) :=
  Measure.pi (fun _ => (gaussianReal 0 (1 / 2)).prod (gaussianReal 0 (1 / 2)))

noncomputable def envelope {n : ℕ} (σ W : ℝ) (z : Fin (n+2) → ℝ × ℝ)
    (i : Fin (n+2)) : ℝ :=
  let μ := portCoeff W i
  let s := Real.sqrt (1 - μ^2)
  let a := σ * (s * (z i).1 + μ * (z 0).1)
  let b := σ * (s * (z i).2 + μ * (z 0).2)
  Real.sqrt (a^2 + b^2)

noncomputable def idealOut (n : ℕ) (σ W Θ γ : ℝ) : ℝ :=
  (sampleLaw n {z | ∀ i : Fin (n+2), envelope σ W z i < Real.sqrt (γ / Θ)}).toReal

def claim_1 : Prop :=
  ∀ (σ W Θ γ : ℝ), 0 < σ → 0 < W → 0 < Θ → 0 ≤ γ →
    (∀ (n : ℕ) (j : Fin (n+1)), |portCoeff (n:=n) W j.succ| ≠ 1) →
    Tendsto (fun n : ℕ => idealOut n σ W Θ γ) atTop (𝓝 0)

end Audit.A10907s9
