import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3672s18

def HasRandomGraphModel (n : ℕ) (Ω : Type) [MeasurableSpace Ω] : Prop :=
  ∃ (μ : MeasureTheory.Measure Ω) (a : ℕ → ℕ → Ω → ℝ),
    MeasureTheory.IsProbabilityMeasure μ ∧
    (∀ i j, Measurable (a i j)) ∧
    (∀ ω i, a i i ω = 0) ∧
    (∀ ω i j, a i j ω = a j i ω) ∧
    ProbabilityTheory.iIndepFun
      (fun p : {p : ℕ × ℕ // 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ n} => a p.1.1 p.1.2) μ ∧
    ∀ i j, 1 ≤ i → i < j → j ≤ n →
      (∫ ω, a i j ω ∂μ = 1 / 2) ∧
      ProbabilityTheory.variance (fun ω => (a i j ω) ^ 2) μ = 1 / 4 ∧
      ∀ k : ℕ, 1 ≤ k → ∫ ω, (a i j ω) ^ (2 * k) ∂μ = (1 / 4 : ℝ) ^ k

def claim_1 : Prop :=
  ∀ n : ℕ, ∃ Ω : Type, ∃ inst : MeasurableSpace Ω, @HasRandomGraphModel n Ω inst

end Audit.A3672s18
