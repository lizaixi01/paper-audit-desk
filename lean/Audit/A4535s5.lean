import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4535s5

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal Classical

def claim_1 : Prop :=
  ∀ {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ}, 0 < n → ∀ (X : Fin n → Ω → E) (g : (Fin n → E) → ℝ) (c : Fin n → ℝ),
    iIndepFun X P → (∀ i j, IdentDistrib (X i) (X j) P P) →
    (∀ (j : Fin n) (x : Fin n → E) (a : E), |g x - g (Function.update x j a)| ≤ c j) →
    let Z := fun ω => g (fun i => X i ω)
    Integrable Z P → ∀ t : ℝ, 0 ≤ t →
    let B := Real.exp (-(2 * t^2) / ∑ i, (c i)^2)
    P.real {ω | Z ω - (∫ s, Z s ∂P) ≥ t} ≤ B ∧
    P.real {ω | Z ω - (∫ s, Z s ∂P) ≤ -t} ≤ B

end Audit.A4535s5
