import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3808s5

open MeasureTheory

noncomputable def outerOp (d : ℕ) (y : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (innerSL ℝ y).smulRight y

noncomputable def sampleAvgOp (d q : ℕ) (y : Fin q → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (1 / (q : ℝ)) • ∑ i : Fin q, outerOp d (y i)

def claim_1 : Prop :=
  ∃ C : ℝ, ∀ (d q : ℕ) (M : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (μ : Measure (EuclideanSpace ℝ (Fin d))),
    IsProbabilityMeasure μ → 0 < q → μ Ω = 1 →
    (∀ y ∈ Ω, ‖y‖ ≤ M) →
    ‖∫ y, outerOp d y ∂μ‖ ≤ 1 →
    ∫ ys, ‖sampleAvgOp d q ys - ∫ z, outerOp d z ∂μ‖
      ∂(Measure.pi (fun _ : Fin q => μ)) ≤
      min (C * M * Real.sqrt (Real.log (q : ℝ) / (q : ℝ))) 1

end Audit.A3808s5
