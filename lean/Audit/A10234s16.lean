import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10234s16

open MeasureTheory

noncomputable def marginalX (ν : Measure (ℝ × ℝ)) : Measure ℝ :=
  Measure.map (fun z : ℝ × ℝ => z.1) ν

noncomputable def marginalY (ν : Measure (ℝ × ℝ)) : Measure ℝ :=
  Measure.map (fun z : ℝ × ℝ => z.2) ν

noncomputable def charFun (μ : Measure ℝ) (t : ℝ) : ℂ :=
  ∫ x : ℝ, Complex.exp (Complex.I * ((t * x : ℝ) : ℂ)) ∂μ

noncomputable def jointCharFun (ν : Measure (ℝ × ℝ)) (t s : ℝ) : ℂ :=
  ∫ z : ℝ × ℝ, Complex.exp (Complex.I * ((t * z.1 + s * z.2 : ℝ) : ℂ)) ∂ν

noncomputable def distanceCovSq
    (ν : Measure (ℝ × ℝ)) (w : ℝ × ℝ → ℝ) (ε : ℝ) : ℝ :=
  ∫ z : ℝ × ℝ,
    Complex.normSq
      (jointCharFun ν (ε * z.1) (ε * z.2) -
        charFun (marginalX ν) (ε * z.1) *
        charFun (marginalY ν) (ε * z.2)) * w z
    ∂volume

noncomputable def distanceVarSq
    (μ : Measure ℝ) (w : ℝ × ℝ → ℝ) (ε : ℝ) : ℝ :=
  ∫ z : ℝ × ℝ,
    Complex.normSq
      (charFun μ (ε * (z.1 + z.2)) -
        charFun μ (ε * z.1) * charFun μ (ε * z.2)) * w z
    ∂volume

noncomputable def meanX (ν : Measure (ℝ × ℝ)) : ℝ :=
  ∫ z : ℝ × ℝ, z.1 ∂ν

noncomputable def meanY (ν : Measure (ℝ × ℝ)) : ℝ :=
  ∫ z : ℝ × ℝ, z.2 ∂ν

noncomputable def covarianceXY (ν : Measure (ℝ × ℝ)) : ℝ :=
  ∫ z : ℝ × ℝ, (z.1 - meanX ν) * (z.2 - meanY ν) ∂ν

noncomputable def varianceX (ν : Measure (ℝ × ℝ)) : ℝ :=
  ∫ z : ℝ × ℝ, (z.1 - meanX ν) ^ 2 ∂ν

noncomputable def varianceY (ν : Measure (ℝ × ℝ)) : ℝ :=
  ∫ z : ℝ × ℝ, (z.2 - meanY ν) ^ 2 ∂ν

noncomputable def pearsonRhoSq (ν : Measure (ℝ × ℝ)) : ℝ :=
  (covarianceXY ν) ^ 2 / (varianceX ν * varianceY ν)

def finiteVariance (ν : Measure (ℝ × ℝ)) : Prop :=
  Integrable (fun z : ℝ × ℝ => (z.1) ^ 2) ν ∧
    Integrable (fun z : ℝ × ℝ => (z.2) ^ 2) ν

def claim_1 : Prop :=
  ∀ (ν : Measure (ℝ × ℝ)),
    IsProbabilityMeasure ν →
    finiteVariance ν →
    ∀ (w : ℝ × ℝ → ℝ),
      (∀ z : ℝ × ℝ, 0 < w z) →
      Integrable w volume →
      Filter.Tendsto
        (fun ε : ℝ =>
          distanceCovSq ν w ε /
            Real.sqrt (distanceVarSq (marginalX ν) w ε *
              distanceVarSq (marginalY ν) w ε))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (nhds (pearsonRhoSq ν))

end Audit.A10234s16
