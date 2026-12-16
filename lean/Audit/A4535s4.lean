import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4535s4

open MeasureTheory ProbabilityTheory

/-- Berry-Esseen, Appendix Theorem 9. Positive standard deviation is
required by the normalization. The uniform bound is stated pointwise. -/
def claim_1 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n : ℕ), 0 < n →
    ∀ (Y : Fin n → Ω → ℝ) (μ σ : ℝ), 0 < σ →
    (∀ i, Measurable (Y i)) → iIndepFun Y P →
    (∀ i j, P.map (Y i) = P.map (Y j)) →
    (∀ i, Integrable (Y i) P ∧ (∫ ω, Y i ω ∂P) = μ) →
    (∀ i, Integrable (fun ω => (Y i ω - μ)^2) P ∧
      (∫ ω, (Y i ω - μ)^2 ∂P) = σ^2) →
    (∀ i, Integrable (fun ω => |Y i ω - μ|^3) P) →
    ∀ (j : Fin n) (s : ℝ),
      |P.real {ω | Real.sqrt n * (((∑ i, Y i ω) / (n : ℝ)) - μ) / σ ≤ s} -
        (gaussianReal 0 1).real (Set.Iic s)| ≤
      (4748 / 10000 : ℝ) * (∫ ω, |Y j ω - μ|^3 ∂P) /
        (σ^3 * Real.sqrt n)

end Audit.A4535s4
