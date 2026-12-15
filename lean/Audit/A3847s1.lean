import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3847s1

noncomputable def mapeLoss (m t : ℝ) : ENNReal :=
  if t = 0 then
    if m = 0 then 1 else ⊤
  else ENNReal.ofReal (abs (m - t) / abs t)

noncomputable def J (μ : MeasureTheory.Measure ℝ) (m : ℝ) : ENNReal :=
  ∫⁻ x, mapeLoss m x ∂μ

noncomputable def posInterval (k : ℕ) : Set ℝ :=
  {x : ℝ | (1 : ℝ) / ((k + 2 : ℕ) : ℝ) < x ∧ x ≤ (1 : ℝ) / ((k + 1 : ℕ) : ℝ)}

noncomputable def negInterval (k : ℕ) : Set ℝ :=
  {x : ℝ | -(1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ x ∧ x < -(1 : ℝ) / ((k + 2 : ℕ) : ℝ)}

noncomputable def cond1 (μ : MeasureTheory.Measure ℝ) : Prop :=
  μ {(0 : ℝ)} = 0

noncomputable def cond2 (μ : MeasureTheory.Measure ℝ) : Prop :=
  (∑' k : ℕ, ((k + 1 : ℕ) : ENNReal) * μ (posInterval k)) < ⊤

noncomputable def cond3 (μ : MeasureTheory.Measure ℝ) : Prop :=
  (∑' k : ℕ, ((k + 1 : ℕ) : ENNReal) * μ (negInterval k)) < ⊤

noncomputable def claim_1 : Prop :=
  ∀ (μ : MeasureTheory.Measure ℝ),
    ((∀ m : ℝ, J μ m < ⊤) ↔ (cond1 μ ∧ cond2 μ ∧ cond3 μ)) ∧
    (¬(cond1 μ ∧ cond2 μ ∧ cond3 μ) → ∀ m : ℝ, m ≠ 0 → J μ m = ⊤)

end Audit.A3847s1
