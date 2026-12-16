import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3847s1

noncomputable def mapeLoss (p y : ℝ) : ENNReal :=
  if y = 0 then (if p = 0 then 1 else ⊤) else ENNReal.ofReal (|p - y| / |y|)

noncomputable def jFun (μ : MeasureTheory.Measure ℝ) (m : ℝ) : ENNReal :=
  MeasureTheory.lintegral μ (fun t => mapeLoss m t)

noncomputable def mapeCondPos (μ : MeasureTheory.Measure ℝ) : Prop :=
  (∑' k : ℕ, ((k : ENNReal) + 1) * μ (Set.Ioc (1 / ((k : ℝ) + 2)) (1 / ((k : ℝ) + 1)))) ≠ ⊤

noncomputable def mapeCondNeg (μ : MeasureTheory.Measure ℝ) : Prop :=
  (∑' k : ℕ, ((k : ENNReal) + 1) * μ (Set.Ico (-1 / ((k : ℝ) + 1)) (-1 / ((k : ℝ) + 2)))) ≠ ⊤

def claim_1 : Prop :=
  ∀ (μ : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure μ],
    ((∀ m : ℝ, jFun μ m < ⊤) ↔
      (μ ({0} : Set ℝ) = 0 ∧ mapeCondPos μ ∧ mapeCondNeg μ)) ∧
    (¬ (μ ({0} : Set ℝ) = 0 ∧ mapeCondPos μ ∧ mapeCondNeg μ) →
      ∀ m : ℝ, m ≠ 0 → jFun μ m = ⊤)

end Audit.A3847s1
