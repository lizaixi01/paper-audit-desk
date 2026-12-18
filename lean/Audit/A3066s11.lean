import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3066s11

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

def entryBound (D : ℕ) (M a : ℝ) : Prop := a ≤ M ∧ ∃ z : ℤ, a * D = z

def rationalMatrix (D : ℕ) (M : ℝ) (h k : Classifier) (r s : CostRule) : Prop :=
  entryBound D M 0 ∧ entryBound D M 1 ∧
  entryBound D M (-(h.rate/(1-h.rate))) ∧ entryBound D M (-(k.rate/(1-k.rate))) ∧
  entryBound D M r.populationOne.positiveError ∧
  entryBound D M r.populationOne.negativeError ∧
  entryBound D M (-r.populationTwo.positiveError) ∧
  entryBound D M (-r.populationTwo.negativeError) ∧
  entryBound D M s.populationOne.positiveError ∧
  entryBound D M s.populationOne.negativeError ∧
  entryBound D M (-s.populationTwo.positiveError) ∧
  entryBound D M (-s.populationTwo.negativeError)

def costGapAtMost (h k : Classifier) (r : CostRule) (δ : ℝ) : Prop :=
  |weightedError h r.populationOne - weightedError k r.populationTwo| ≤ δ

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (D : ℕ) (M : ℝ), 0 < D → ∃ L : ℝ, ∀ (h k : Classifier) (r s : CostRule)
    (δcal δcost : ℝ), h.rate ≠ k.rate → h.calibration ≤ δcal → k.calibration ≤ δcal →
    differentRules h k r s → costGapAtMost h k r δcost → costGapAtMost h k s δcost →
    rationalMatrix D M h k r s →
    let B := L * max (max (2*δcal/(1-h.rate)) (2*δcal/(1-k.rate))) δcost
    falsePos h ≤ B ∧ falseNeg h ≤ B ∧ falsePos k ≤ B ∧ falseNeg k ≤ B

end Audit.A3066s11
