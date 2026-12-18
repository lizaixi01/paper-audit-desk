import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3066s1

open MeasureTheory

abbrev UnitScore := Set.Icc (0 : ℝ) 1

noncomputable def deviations (μ ν : Measure UnitScore) : Set ℝ :=
  {r | ∃ f : UnitScore → ℝ, Measurable f ∧ (∀ p, |f p| ≤ 1) ∧
    (∫ p, f p ∂ν) - (∫ p, p.val * f p ∂μ) = r}

structure Classifier where
  distribution : Measure UnitScore
  positives : Measure UnitScore
  positives_le : positives ≤ distribution
  probability : IsProbabilityMeasure distribution
  rate : ℝ
  rate_pos : 0 < rate
  rate_lt_one : rate < 1
  positive_mass : (∫ _ : UnitScore, (1 : ℝ) ∂positives) = rate
  calibration : ℝ
  calibration_spec : IsGreatest (deviations distribution positives) calibration

noncomputable def falsePos (h : Classifier) : ℝ :=
  ((∫ p, p.val ∂h.distribution) - (∫ p, p.val ∂h.positives))/(1-h.rate)

noncomputable def falseNeg (h : Classifier) : ℝ :=
  (h.rate - (∫ p, p.val ∂h.positives))/h.rate

structure Weights where
  positiveError : ℝ
  negativeError : ℝ
  positiveWeight : 0 ≤ positiveError
  negativeWeight : 0 ≤ negativeError
  oneStrict : 0 < positiveError ∨ 0 < negativeError

noncomputable def weightedError (h : Classifier) (w : Weights) : ℝ :=
  w.positiveError * falsePos h + w.negativeError * falseNeg h

structure CostRule where
  populationOne : Weights
  populationTwo : Weights

def sameCost (h k : Classifier) (r : CostRule) : Prop :=
  weightedError h r.populationOne = weightedError k r.populationTwo

def differentRules (h k : Classifier) (r s : CostRule) : Prop :=
  ¬ ∀ x y : Classifier, x.rate = h.rate → y.rate = k.rate →
    (sameCost x y r ↔ sameCost x y s)

def perfect (h : Classifier) : Prop := falsePos h = 0 ∧ falseNeg h = 0

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (h k : Classifier) (r s : CostRule), h.calibration = 0 → k.calibration = 0 →
    h.rate ≠ k.rate → differentRules h k r s → sameCost h k r → sameCost h k s →
    perfect h ∧ perfect k

end Audit.A3066s1
