import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4535s6

open MeasureTheory ProbabilityTheory

/-- Bernstein, Theorem 12. Use the centered exponential moment
condition in the definition, with strict open interval for the parameter. -/
def claim_1 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n : ℕ), 0 < n →
    ∀ (X : Fin n → Ω → ℝ) (μ v : ℝ), 0 < v →
    (∀ i, Measurable (X i)) → iIndepFun X P →
    (∀ i j, P.map (X i) = P.map (X j)) →
    (∀ i, Integrable (X i) P ∧ (∫ ω, X i ω ∂P) = μ) →
    (∀ (i : Fin n) (r : ℝ), |r| < 1 / v →
      Integrable (fun ω => Real.exp (r * (X i ω - μ))) P ∧
      (∫ ω, Real.exp (r * (X i ω - μ)) ∂P) ≤ Real.exp (v^2*r^2/2)) →
    ∀ t : ℝ, 0 ≤ t →
    P.real {ω | t ≤ |(∑ i, X i ω) / (n : ℝ) - μ|} ≤
      2 * Real.exp (-(n : ℝ) * min (t/(2*v)) (t^2/(2*v^2)))

end Audit.A4535s6
