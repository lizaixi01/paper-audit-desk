import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10907s2

open MeasureTheory ProbabilityTheory

noncomputable def ordinaryZero (x : ℝ) : ℝ :=
  ∑' m : ℕ, (-1 : ℝ) ^ m * (x / 2) ^ (2 * m) / (m.factorial : ℝ) ^ 2

noncomputable def modifiedZero (x : ℝ) : ℝ :=
  ∑' m : ℕ, (x / 2) ^ (2 * m) / (m.factorial : ℝ) ^ 2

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

noncomputable def twoPortDensity (σ W : ℝ) (r : Fin 2 → ℝ) : ℝ :=
  let μ := portCoeff (n:=0) W 1
  if 0 ≤ r 0 ∧ 0 ≤ r 1 then
    (4 * r 0 * r 1 / (σ^4 * (1 - μ^2))) *
      Real.exp (-((r 0)^2) / σ^2) *
      Real.exp (-((r 1)^2 + μ^2 * (r 0)^2) / (σ^2 * (1 - μ^2))) *
      modifiedZero (2 * μ * r 0 * r 1 / (σ^2 * (1 - μ^2)))
  else 0

def claim_1 : Prop :=
  ∀ σ W : ℝ, 0 < σ → 0 < W →
    (sampleLaw 0).map (envelope (n:=0) σ W) =
      (volume : Measure (Fin 2 → ℝ)).withDensity
        (fun r => ENNReal.ofReal (twoPortDensity σ W r))

end Audit.A10907s2
