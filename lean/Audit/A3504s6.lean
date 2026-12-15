import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3504s6

open MeasureTheory

noncomputable def conditionalRate {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (S T : Set Ω) : ℝ :=
  (μ (S ∩ T)).toReal / (μ S).toReal

noncomputable def restrictedRate {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A Y : Ω → Bool) (R : Ω → ℝ)
    (a y : Bool) (t : ℝ) : ℝ :=
  conditionalRate μ {ω | A ω = a ∧ Y ω = y} {ω | t < R ω}

noncomputable def restrictedCurve {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A Y : Ω → Bool) (R : Ω → ℝ)
    (a y : Bool) : Set (ℝ × ℝ) :=
  {p | ∃ t ∈ Set.Icc (0 : ℝ) 1,
    p = (restrictedRate μ A Y R a false t, restrictedRate μ A Y R a true t)}

noncomputable def conditionalKolmogorovDistance {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A Y : Ω → Bool) (R R' : Ω → ℝ) : ℝ :=
  max
    (max
      (sSup {x : ℝ | ∃ t ∈ Set.Icc (0 : ℝ) 1,
        x = |restrictedRate μ A Y R false false t -
          restrictedRate μ A Y R' false false t|})
      (sSup {x : ℝ | ∃ t ∈ Set.Icc (0 : ℝ) 1,
        x = |restrictedRate μ A Y R false true t -
          restrictedRate μ A Y R' false true t|}))
    (max
      (sSup {x : ℝ | ∃ t ∈ Set.Icc (0 : ℝ) 1,
        x = |restrictedRate μ A Y R true false t -
          restrictedRate μ A Y R' true false t|})
      (sSup {x : ℝ | ∃ t ∈ Set.Icc (0 : ℝ) 1,
        x = |restrictedRate μ A Y R true true t -
          restrictedRate μ A Y R' true true t|}))

def claim_1 : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω),
    IsProbabilityMeasure μ →
    ∀ (A Y : Ω → Bool) (R R' : Ω → ℝ),
      Measurable A → Measurable Y → Measurable R → Measurable R' →
      (∀ ω, R ω ∈ Set.Icc (0 : ℝ) 1) →
      (∀ ω, R' ω ∈ Set.Icc (0 : ℝ) 1) →
      ∀ (a y : Bool) (p : ℝ × ℝ),
        p ∈ restrictedCurve μ A Y R a y →
        ∃ q ∈ restrictedCurve μ A Y R' a y,
          Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) ≤
            Real.sqrt 2 * conditionalKolmogorovDistance μ A Y R R'

end Audit.A3504s6
