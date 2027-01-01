import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10234s37

noncomputable def marginalX (ν : MeasureTheory.Measure (ℝ × ℝ)) :
    MeasureTheory.Measure ℝ :=
  MeasureTheory.Measure.map (fun z : ℝ × ℝ => z.1) ν

noncomputable def marginalY (ν : MeasureTheory.Measure (ℝ × ℝ)) :
    MeasureTheory.Measure ℝ :=
  MeasureTheory.Measure.map (fun z : ℝ × ℝ => z.2) ν

noncomputable def charOne (μ : MeasureTheory.Measure ℝ) (t : ℝ) : ℂ :=
  MeasureTheory.integral μ
    (fun x : ℝ => Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)))

noncomputable def charTwo (ν : MeasureTheory.Measure (ℝ × ℝ))
    (t s : ℝ) : ℂ :=
  MeasureTheory.integral ν
    (fun z : ℝ × ℝ =>
      Complex.exp
        (Complex.I * ((t : ℂ) * (z.1 : ℂ) + (s : ℂ) * (z.2 : ℂ))))

noncomputable def charSelfOne (μ : MeasureTheory.Measure ℝ)
    (t s : ℝ) : ℂ :=
  MeasureTheory.integral μ
    (fun x : ℝ => Complex.exp (Complex.I * ((t + s : ℝ) : ℂ) * (x : ℂ)))

noncomputable def kernelAlphaTwo (t s : ℝ) : ℝ :=
  1 / ((|t| ^ (3 : ℕ)) * (|s| ^ (3 : ℕ)))

noncomputable def weightedEnergyJoint
    (ν : MeasureTheory.Measure (ℝ × ℝ)) : ℝ :=
  MeasureTheory.integral MeasureTheory.volume
    (fun t : ℝ =>
      MeasureTheory.integral MeasureTheory.volume
        (fun s : ℝ =>
          Complex.normSq
            (charTwo ν t s -
              charOne (marginalX ν) t * charOne (marginalY ν) s) *
          kernelAlphaTwo t s))

noncomputable def weightedEnergySelf
    (μ : MeasureTheory.Measure ℝ) : ℝ :=
  MeasureTheory.integral MeasureTheory.volume
    (fun t : ℝ =>
      MeasureTheory.integral MeasureTheory.volume
        (fun s : ℝ =>
          Complex.normSq
            (charSelfOne μ t s - charOne μ t * charOne μ s) *
          kernelAlphaTwo t s))

noncomputable def distanceCorrelationSquaredAlphaTwo
    (ν : MeasureTheory.Measure (ℝ × ℝ)) : ℝ :=
  let vx := weightedEnergySelf (marginalX ν)
  let vy := weightedEnergySelf (marginalY ν)
  if vx * vy > 0 then
    weightedEnergyJoint ν / Real.sqrt (vx * vy)
  else
    0

noncomputable def distanceCorrelationAlphaTwo
    (ν : MeasureTheory.Measure (ℝ × ℝ)) : ℝ :=
  Real.sqrt (distanceCorrelationSquaredAlphaTwo ν)

noncomputable def meanOne (μ : MeasureTheory.Measure ℝ) : ℝ :=
  MeasureTheory.integral μ (fun x : ℝ => x)

noncomputable def varianceOne (μ : MeasureTheory.Measure ℝ) : ℝ :=
  MeasureTheory.integral μ
    (fun x : ℝ => (x - meanOne μ) ^ (2 : ℕ))

noncomputable def covarianceTwo
    (ν : MeasureTheory.Measure (ℝ × ℝ)) : ℝ :=
  MeasureTheory.integral ν
    (fun z : ℝ × ℝ =>
      (z.1 - meanOne (marginalX ν)) *
        (z.2 - meanOne (marginalY ν)))

noncomputable def productMomentCorrelation
    (ν : MeasureTheory.Measure (ℝ × ℝ)) : ℝ :=
  let vx := varianceOne (marginalX ν)
  let vy := varianceOne (marginalY ν)
  if vx * vy > 0 then
    covarianceTwo ν / Real.sqrt (vx * vy)
  else
    0

def claim_1 : Prop :=
  ∀ (ν : MeasureTheory.Measure (ℝ × ℝ)),
    MeasureTheory.IsProbabilityMeasure ν →
    MeasureTheory.Integrable (fun x : ℝ => x ^ (2 : ℕ)) (marginalX ν) →
    MeasureTheory.Integrable (fun y : ℝ => y ^ (2 : ℕ)) (marginalY ν) →
    distanceCorrelationAlphaTwo ν = |productMomentCorrelation ν|

end Audit.A10234s37
