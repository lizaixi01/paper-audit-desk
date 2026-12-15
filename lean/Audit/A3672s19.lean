import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3672s19

open MeasureTheory ProbabilityTheory

noncomputable def claim_1 : Prop :=
  ∀ (n : ℕ) (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (a : Fin n → Fin n → Ω → ℝ),
    (∀ i j, Measurable (a i j)) →
    (∀ i j, a i j = a j i) →
    (∀ i ω, a i i ω = 0) →
    (∀ i j : Fin n, i < j → ∀ ω, a i j ω = 0 ∨ a i j ω = 1) →
    (∀ i j : Fin n, i < j → μ.real {ω | a i j ω = 1} = 1 / 2) →
    (∀ i j : Fin n, i < j → μ.real {ω | a i j ω = 0} = 1 / 2) →
    iIndepFun (fun p : {p : Fin n × Fin n // p.1 < p.2} => a p.1.1 p.1.2) μ →
    ∀ i j : Fin n, i < j →
      (∫ ω, a i j ω ∂μ) = 1 / 2 ∧
      ∃ σ : ℝ, variance (fun ω => (a i j ω) ^ 2) μ = 1 / 4 ∧ (1 / 4 : ℝ) = σ ^ 2

end Audit.A3672s19
