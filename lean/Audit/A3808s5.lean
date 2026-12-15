import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3808s5

def claim_1 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (d q : ℕ) (_hq : 1 ≤ q) (Ω : Set (EuclideanSpace ℝ (Fin d)))
      (p : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d)))
      (_hp : MeasureTheory.IsProbabilityMeasure p) (_hΩ : p Ω = 1)
      (M : ℝ) (_hM : ∀ y ∈ Ω, ‖y‖ ≤ M)
      (_hE : ‖∫ y, ContinuousLinearMap.smulRight
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) y) y ∂p‖ ≤ 1)
      (α : Type*) (_hm : MeasurableSpace α)
      (μ : MeasureTheory.Measure α) (_hμ : MeasureTheory.IsProbabilityMeasure μ)
      (Y : Fin q → α → EuclideanSpace ℝ (Fin d))
      (_hYm : ∀ i, Measurable (Y i))
      (_hYdist : ∀ i, μ.map (Y i) = p)
      (_hYindep : ProbabilityTheory.iIndepFun (fun i => Y i) μ),
      ∫ ω, ‖(1 / (q : ℝ)) • ∑ i, ContinuousLinearMap.smulRight
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (Y i ω)) (Y i ω)
        - ∫ y, ContinuousLinearMap.smulRight
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) y) y ∂p‖ ∂μ
        ≤ min (C * M * Real.sqrt (Real.log (q : ℝ) / (q : ℝ))) 1

end Audit.A3808s5
