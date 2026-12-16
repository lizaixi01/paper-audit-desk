import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3504s6

noncomputable def condProb {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (R : Ω → ℝ) (A Y : Ω → Fin 2) (a y : Fin 2) (t : ℝ) : ℝ :=
  (μ {ω : Ω | t < R ω ∧ A ω = a ∧ Y ω = y}).toReal / (μ {ω : Ω | A ω = a ∧ Y ω = y}).toReal

noncomputable def kolmogorovDist {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (R R' : Ω → ℝ) (A Y : Ω → Fin 2) : ℝ :=
  ⨆ a : Fin 2, ⨆ y : Fin 2, ⨆ t : Set.Icc (0 : ℝ) 1,
    |condProb μ R A Y a y (t : ℝ) - condProb μ R' A Y a y (t : ℝ)|

noncomputable def rocPoint {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (R : Ω → ℝ) (A Y : Ω → Fin 2) (a : Fin 2) (t : ℝ) : ℝ × ℝ :=
  (condProb μ R A Y a 0 t, condProb μ R A Y a 1 t)

def restrictedRocCurve {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (R : Ω → ℝ) (A Y : Ω → Fin 2) (a : Fin 2) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | ∃ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 ∧ p = rocPoint μ R A Y a t}

def claim_1 : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (A Y : Ω → Fin 2) (R R' : Ω → ℝ),
    Measurable A → Measurable Y → Measurable R → Measurable R' →
    (∀ ω : Ω, R ω ∈ Set.Icc (0 : ℝ) 1) → (∀ ω : Ω, R' ω ∈ Set.Icc (0 : ℝ) 1) →
    ∀ (a : Fin 2) (p : ℝ × ℝ), p ∈ restrictedRocCurve μ R A Y a →
    ∃ q : ℝ × ℝ, q ∈ restrictedRocCurve μ R' A Y a ∧
      Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) ≤ Real.sqrt 2 * kolmogorovDist μ R R' A Y

end Audit.A3504s6
