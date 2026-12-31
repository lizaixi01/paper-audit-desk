import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10236s70

def claim_1 : Prop :=
  ∀ (n p : ℕ), n < p →
  ∀ (μ : MeasureTheory.Measure (Fin p → ℝ))
    [MeasureTheory.IsProbabilityMeasure μ],
    (∀ x : Fin p → ℝ, μ {x} = 0) →
    (∀ A : Matrix (Fin p) (Fin p) ℝ,
      A.transpose * A = 1 →
        MeasureTheory.Measure.map (fun x : Fin p → ℝ => A.mulVec x) μ = μ) →
    let ν : MeasureTheory.Measure (Matrix (Fin n) (Fin p) ℝ) :=
      MeasureTheory.Measure.pi (fun _ : Fin n => μ)
    ν {M : Matrix (Fin n) (Fin p) ℝ |
      LinearIndependent ℝ (fun i : Fin n => M i)} = 1

end Audit.A10236s70
