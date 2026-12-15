import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3571s3

open MeasureTheory ProbabilityTheory Real

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

def IsTauSubgaussian (τ : ℝ) (Y : Ω → ℝ) : Prop :=
  ∀ t : ℝ, Integrable (fun ω => exp (t * Y ω)) μ ∧
    ∫ ω, exp (t * Y ω) ∂μ ≤ exp (t ^ 2 * τ ^ 2 / 2)

def claim_1 : Prop :=
  ∀ (Ω : Type*) (_ : MeasurableSpace Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X Y : Ω → ℝ) (τ : ℝ),
    Measurable X → Measurable Y →
    Integrable X μ → Integrable (fun ω => X ω ^ 2) μ →
    Integrable (fun ω => X ω * exp (Y ω)) μ →
    0 ≤ τ → τ ≤ 1 / 3 →
    IsTauSubgaussian (μ := μ) τ Y →
    (∫ ω, X ω * exp (Y ω) ∂μ ≤
        ∫ ω, X ω ∂μ + sqrt (∫ ω, X ω ^ 2 ∂μ) * (τ + 3 * τ ^ 2)) ∧
    (∫ ω, X ω ∂μ + sqrt (∫ ω, X ω ^ 2 ∂μ) * (τ + 3 * τ ^ 2) ≤
        ∫ ω, X ω ∂μ + (sqrt (variance X μ) + ∫ ω, X ω ∂μ) * (τ + 3 * τ ^ 2))

end Audit.A3571s3
