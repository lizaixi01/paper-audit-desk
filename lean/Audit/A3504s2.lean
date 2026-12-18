import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3504s2

open MeasureTheory

noncomputable def positiveRate {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (Y A f : Ω → Fin 2) (a y : Fin 2) : ℝ :=
  (μ {ω | f ω = 1 ∧ A ω = a ∧ Y ω = y}).toReal /
    (μ {ω | A ω = a ∧ Y ω = y}).toReal

noncomputable def ratePair {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (Y A f : Ω → Fin 2) (a : Fin 2) : ℝ × ℝ :=
  (positiveRate μ Y A f a 0, positiveRate μ Y A f a 1)

noncomputable def attainablePolygon {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (Y A f : Ω → Fin 2) (a : Fin 2) : Set (ℝ × ℝ) :=
  convexHull ℝ {(0,0), ratePair μ Y A f a, ratePair μ Y A (fun ω => 1 - f ω) a, (1,1)}

def postprocessed {Ω U : Type} [MeasurableSpace Ω] [MeasurableSpace U] (μ : Measure Ω)
    (X : Ω → U) (Y A f g : Ω → Fin 2) : Prop :=
  ∀ a b c y : Fin 2, ∀ S : Set U, MeasurableSet S →
    (μ {ω | g ω = c ∧ X ω ∈ S ∧ Y ω = y ∧ f ω = b ∧ A ω = a}).toReal *
    (μ {ω | f ω = b ∧ A ω = a}).toReal =
    (μ {ω | g ω = c ∧ f ω = b ∧ A ω = a}).toReal *
    (μ {ω | X ω ∈ S ∧ Y ω = y ∧ f ω = b ∧ A ω = a}).toReal

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (Ω U : Type) [MeasurableSpace Ω] [MeasurableSpace U] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : Ω → U) (Y A f g : Ω → Fin 2),
    Measurable X → Measurable Y → Measurable A → Measurable f → Measurable g →
    (∀ a y, 0 < (μ {ω | A ω = a ∧ Y ω = y}).toReal) →
    ((∀ a, ratePair μ Y A g a ∈ attainablePolygon μ Y A f a) ↔ postprocessed μ X Y A f g)

end Audit.A3504s2
