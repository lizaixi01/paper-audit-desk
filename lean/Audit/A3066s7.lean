import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3066s7

open MeasureTheory

structure GroupLaw where
  baseRate : ℝ
  score : Measure ℝ
  positive : ℝ → ℝ
  score_univ : score Set.univ = 1
  baseRate_eq : baseRate = ∫ v, positive v ∂score
  positive_range : ∀ v, positive v ∈ Set.Icc (0 : ℝ) 1
  score_support : Function.support (fun v => score {v}) ⊆ Set.Icc (0 : ℝ) 1

noncomputable def GroupLaw.calibrationGap (C : GroupLaw) : ℝ :=
  ∫ v in Set.Icc (0 : ℝ) 1, |C.positive v - v| ∂C.score

noncomputable def GroupLaw.falsePositive (C : GroupLaw) : ℝ :=
  (∫ v, v * (1 - C.positive v) ∂C.score) /
    (∫ v, 1 - C.positive v ∂C.score)

noncomputable def GroupLaw.falseNegative (C : GroupLaw) : ℝ :=
  (∫ v, (1 - v) * C.positive v ∂C.score) / C.baseRate

noncomputable def GroupLaw.cost (C : GroupLaw) (a b : ℝ) : ℝ :=
  a * C.falsePositive + b * C.falseNegative

def claim_1 : Prop :=
  ∀ (C C' : GroupLaw) (a b δcal : ℝ),
    C'.baseRate = C.baseRate →
    0 ≤ a → 0 ≤ b → (a ≠ 0 ∨ b ≠ 0) →
    C.calibrationGap = δcal →
    (C'.falsePositive < C.falsePositive - 4 * δcal / (1 - C.baseRate) ∨
      C'.falseNegative < C.falseNegative - 4 * δcal / C.baseRate) →
    C'.cost a b < C.cost a b ∨ C.calibrationGap > δcal

end Audit.A3066s7
