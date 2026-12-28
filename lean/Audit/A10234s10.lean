import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10234s10

open MeasureTheory
open scoped Classical

def complexNormSq (z : ℂ) : ℝ := z.re ^ 2 + z.im ^ 2

noncomputable def cOne : ℝ := Real.pi

noncomputable def stdMarginalChar (t : ℝ) : ℂ :=
  Complex.exp (-((t : ℂ) ^ 2 / 2))

noncomputable def stdJointChar (ρ t s : ℝ) : ℂ :=
  Complex.exp (-(((t : ℂ) ^ 2 + (s : ℂ) ^ 2) / 2 + (ρ : ℂ) * (t : ℂ) * (s : ℂ)))

noncomputable def stdDistanceCovSq (ρ : ℝ) : ℝ :=
  (1 / (cOne * cOne)) *
    ∫ t : ℝ, ∫ s : ℝ,
      complexNormSq (stdJointChar ρ t s - stdMarginalChar t * stdMarginalChar s) /
        ((|t| ^ 2) * (|s| ^ 2))

noncomputable def stdDistanceVarSq : ℝ :=
  stdDistanceCovSq 1

noncomputable def stdDistanceCorrSq (ρ : ℝ) : ℝ :=
  if 0 < stdDistanceVarSq * stdDistanceVarSq then
    stdDistanceCovSq ρ / Real.sqrt (stdDistanceVarSq * stdDistanceVarSq)
  else 0

noncomputable def stdDistanceCorr (ρ : ℝ) : ℝ :=
  Real.sqrt (stdDistanceCorrSq ρ)

noncomputable def stdDenominator : ℝ :=
  1 + Real.pi / 3 - Real.sqrt 3

noncomputable def stdNumerator (ρ : ℝ) : ℝ :=
  ρ * Real.arcsin ρ + Real.sqrt (1 - ρ ^ 2) -
    ρ * Real.arcsin (ρ / 2) - Real.sqrt (4 - ρ ^ 2) + 1

noncomputable def stdLimitConstant : ℝ :=
  1 / (2 * Real.sqrt stdDenominator)

def claim_1 : Prop :=
  (∀ ρ : ℝ, -1 ≤ ρ → ρ ≤ 1 →
    stdDistanceCorr ρ ≤ |ρ| ∧
    (stdDistanceCorr ρ) ^ 2 = stdNumerator ρ / stdDenominator) ∧
  (sInf { y : ℝ | ∃ ρ : ℝ, -1 ≤ ρ ∧ ρ ≤ 1 ∧ ρ ≠ 0 ∧
      y = stdDistanceCorr ρ / |ρ| } = stdLimitConstant ∧
    Filter.Tendsto (fun ρ : ℝ => stdDistanceCorr ρ / |ρ|)
      (nhdsWithin (0 : ℝ) { ρ : ℝ | ρ ≠ 0 })
      (nhds stdLimitConstant))

end Audit.A10234s10
