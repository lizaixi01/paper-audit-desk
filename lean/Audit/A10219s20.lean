import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10219s20

open scoped BigOperators

noncomputable def pairSum
    {Ω E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (a b : Fin n → Ω → ℝ)
    (x : (i j : Fin n) → i ≠ j → E) (ω : Ω) : E :=
  ∑ i : Fin n, ∑ j : Fin n,
    if h : i ≠ j then (a i ω * b j ω) • x i j h else 0

def claim_1 : Prop :=
  ∃ C_D : ℝ, 0 < C_D ∧
    ∀ {Ω : Type} [MeasurableSpace Ω]
      (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
      (n : ℕ) {E : Type}
      [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (η η' : Fin n → Ω → ℝ)
      (x : (i j : Fin n) → i ≠ j → E),
      (∀ i : Fin n, Measurable (η i)) →
      (∀ i : Fin n, Measurable (η' i)) →
      ProbabilityTheory.iIndepFun (Sum.elim η η') μ →
      (MeasureTheory.Measure.map
          (fun ω : Ω => fun i : Fin n => η i ω) μ =
        MeasureTheory.Measure.map
          (fun ω : Ω => fun i : Fin n => η' i ω) μ) →
      ∀ t : ℝ,
        ENNReal.toReal (μ {ω : Ω | t ≤ ‖pairSum η η x ω‖}) ≤
          C_D * ENNReal.toReal
            (μ {ω : Ω | t / C_D < ‖pairSum η η' x ω‖})

end Audit.A10219s20
