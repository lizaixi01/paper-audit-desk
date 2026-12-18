import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3571s3

open MeasureTheory ProbabilityTheory

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ τ : ℝ, 0 < τ → τ ≤ 1/3 →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X Y : Ω → ℝ),
    Integrable X μ →
    Integrable (fun ω => X ω * Real.exp (Y ω)) μ →
    Integrable (fun ω => X ω ^ 2) μ →
    HasSubgaussianMGF Y (‖τ‖₊ ^ 2) μ →
    let m := ∫ ω, X ω ∂μ
    let t := τ + 3*τ^2
    let s := Real.sqrt (∫ ω, X ω^2 ∂μ)
    (∫ ω, X ω * Real.exp (Y ω) ∂μ) ≤ m + s*t ∧
    m + s*t ≤ m + (Real.sqrt (variance X μ) + m)*t

end Audit.A3571s3
