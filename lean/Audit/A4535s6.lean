import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4535s6

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal Classical

def SubExp {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) (μ v : ℝ) :=
  Integrable X P ∧ (∫ ω, X ω ∂P) = μ ∧
  ∀ a : ℝ, |a| < 1 / v →
    Integrable (fun ω => Real.exp (a * (X ω - μ))) P ∧
    (∫ ω, Real.exp (a * (X ω - μ)) ∂P) ≤ Real.exp (v^2 * a^2 / 2)

def claim_1 : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ}, 0 < n → ∀ (X : Fin n → Ω → ℝ) (μ v : ℝ), 0 < v →
    iIndepFun X P → (∀ i j, IdentDistrib (X i) (X j) P P) →
    (∀ i, SubExp P (X i) μ v) → ∀ t : ℝ, 0 ≤ t →
    P.real {ω | |(∑ i, X i ω) / n - μ| ≥ t} ≤
      2 * Real.exp (-(n : ℝ) * min (t / (2 * v)) (t^2 / (2 * v^2)))

end Audit.A4535s6
