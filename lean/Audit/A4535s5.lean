import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4535s5

open MeasureTheory ProbabilityTheory

/-- Bounded differences, Theorem 10. For a nonzero denominator.
With all bounds zero g is constant and the tails at positive t vanish. -/
def claim_1 : Prop :=
  ∀ (Ω E : Type) [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ), 0 < n →
    ∀ (X : Fin n → Ω → E), (∀ i, Measurable (X i)) →
    iIndepFun X P → (∀ i j, P.map (X i) = P.map (X j)) →
    ∀ (g : (Fin n → E) → ℝ) (c : Fin n → ℝ), Measurable g →
    (∀ (j : Fin n) (x : Fin n → E) (u : E),
      |g x - g (Function.update x j u)| ≤ c j) →
    0 < ∑ j, (c j)^2 →
    ∀ t : ℝ, 0 ≤ t →
    let Z := fun ω => g (fun i => X i ω)
    let μ := ∫ ω, Z ω ∂P
    let bound := Real.exp (-(2*t^2) / ∑ j, (c j)^2)
    P.real {ω | t ≤ Z ω - μ} ≤ bound ∧
    P.real {ω | Z ω - μ ≤ -t} ≤ bound

end Audit.A4535s5
