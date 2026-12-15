import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3571s3

open MeasureTheory

def SubgaussianMGF
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Y : Ω → ℝ) (τ : ℝ) : Prop :=
  0 < τ ∧
    ∀ t : ℝ,
      Integrable (fun ω => Real.exp (t * Y ω)) μ →
        ∫ ω, Real.exp (t * Y ω) ∂μ ≤ Real.exp (t ^ 2 * τ ^ 2 / 2)

def claim_1 : Prop :=
  ∀ (Ω : Type*) [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X Y : Ω → ℝ) (τ : ℝ),
    SubgaussianMGF μ Y τ →
    τ ≤ 1 / 3 →
    Integrable X μ →
    Integrable (fun ω => X ω ^ 2) μ →
    Integrable (fun ω => X ω * Real.exp (Y ω)) μ →
      (∫ ω, X ω * Real.exp (Y ω) ∂μ ≤
        (∫ ω, X ω ∂μ) +
          Real.sqrt (∫ ω, X ω ^ 2 ∂μ) * (τ + 3 * τ ^ 2)) ∧
      ((∫ ω, X ω * Real.exp (Y ω) ∂μ) ≤
        (∫ ω, X ω ∂μ) +
          (Real.sqrt (∫ ω, (X ω - ∫ x, X x ∂μ) ^ 2 ∂μ) +
            (∫ ω, X ω ∂μ)) * (τ + 3 * τ ^ 2))

end Audit.A3571s3
