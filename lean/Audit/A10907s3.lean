import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10907s3

open MeasureTheory ProbabilityTheory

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

noncomputable def besselI0 (a : ℝ) : ℝ :=
  (∫ u in (0:ℝ)..Real.pi, Real.exp (a * Real.cos u)) / Real.pi

noncomputable def marcumOne (a b : ℝ) : ℝ :=
  ∫ u in Set.Ioi b, u * Real.exp (-(u^2 + a^2) / 2) * besselI0 (a * u)

noncomputable def jointBelow {n : ℕ} (σ W : ℝ) (r : Fin (n+2) → ℝ) : ℝ :=
  ∫ t in (0:ℝ)..((r 0)^2 / σ^2), Real.exp (-t) *
    ∏ j : Fin (n+1),
      let m := portCoeff W j.succ
      1 - marcumOne (Real.sqrt (2 * m^2 / (1 - m^2)) * Real.sqrt t)
        (Real.sqrt (2 / (σ^2 * (1 - m^2))) * r j.succ)

def claim_1 : Prop :=
  ∀ (n : ℕ) (σ W : ℝ), 0 < σ → 0 < W →
    ∀ r : Fin (n+2) → ℝ, (∀ i, 0 ≤ r i) →
      (((sampleLaw n).map (envelope σ W)) {x | ∀ i, x i < r i}).toReal =
        jointBelow σ W r

end Audit.A10907s3
