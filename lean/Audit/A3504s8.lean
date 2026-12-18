import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3504s8

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal
abbrev Bit := Fin 2

def validSoft {Ω : Type} [MeasurableSpace Ω] (p : Ω → ℝ) : Prop :=
  Measurable p ∧ ∀ w, p w ∈ Set.Icc (0:ℝ) 1

noncomputable def conditionalMass {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (A Y : Ω → Bit) (p : Ω → ℝ) (b a y : Bit) : ℝ :=
  if b = 1 then ∫ w in {w | A w = a ∧ Y w = y}, p w ∂μ
  else ∫ w in {w | A w = a ∧ Y w = y}, (1-p w) ∂μ

noncomputable def conditionalRate {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (A Y : Ω → Bit) (p : Ω → ℝ) (a y : Bit) : ℝ :=
  conditionalMass μ A Y p 1 a y / μ.real {w | A w = a ∧ Y w = y}

def equalOdds {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (A Y : Ω → Bit) (p : Ω → ℝ) : Prop :=
  ∀ y : Bit, conditionalRate μ A Y p 0 y = conditionalRate μ A Y p 1 y

noncomputable def expectedSoftLoss {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (A Y : Ω → Bit) (ell : Bit → Bit → ℝ) (p : Ω → ℝ) : ℝ :=
  ∑ b : Bit, ∑ a : Bit, ∑ y : Bit, ell b y * conditionalMass μ A Y p b a y

abbrev Sample := Bit × Bit × ℝ
abbrev Predictor := Sample → ℝ
def label (w : Sample) : Bit := w.1
def group (w : Sample) : Bit := w.2.1

def sign (a : Bit) : ℝ := if a = 1 then 1 else -1
noncomputable def logit (z : ℝ) : ℝ := 1/(1+Real.exp (-z))

noncomputable def modelI : Measure Sample :=
  ∑ y : Bit, ∑ a : Bit,
    ENNReal.ofReal ((1/2)*logit (2*sign a*sign y)) •
      (gaussianReal (sign y) 1).map (fun x : ℝ => (y,a,x))

noncomputable def modelII : Measure Sample :=
  ∑ y : Bit, ∑ a : Bit,
    (volume.withDensity (fun x : ℝ =>
      ENNReal.ofReal ((1/2) *
        (logit (2*sign a)*gaussianPDFReal (sign a+1) 1 x +
         logit (-2*sign a)*gaussianPDFReal (sign a-1) 1 x) *
        logit (2*sign y*x)))).map (fun x : ℝ => (y,a,x))

def unconstrainedScore (w : Sample) : ℝ := sign w.2.1 + w.2.2
def adjustedScore (w : Sample) : ℝ := w.2.2
def combinedI (w : Sample) : Bit × Bit × ℝ × ℝ :=
  (label w,group w,unconstrainedScore w,adjustedScore w)
def combinedII (w : Sample) : Bit × Bit × ℝ × ℝ :=
  (label w,group w,w.2.2,w.2.2-sign w.2.1)

def featurePredictor (p : Predictor) : Prop :=
  validSoft p ∧ ∃ f : Bit × ℝ → ℝ, Measurable f ∧ ∀ w : Sample, p w = f (w.2.1,w.2.2)

def threshold (r : Sample → ℝ) (p : Predictor) : Prop :=
  (∃ t : ℝ, ∀ w, p w = if t < r w then 1 else 0) ∨
    (∀ w, p w = 0) ∨ (∀ w, p w = 1)

noncomputable def rate (p : Predictor) (y : Bit) : ℝ :=
  (conditionalMass modelI group label p 1 0 y +
    conditionalMass modelI group label p 1 1 y) /
  (modelI.real {w | group w = 0 ∧ label w = y} +
    modelI.real {w | group w = 1 ∧ label w = y})

def fairness (fair : Bool) (p : Predictor) : Prop :=
  if fair then equalOdds modelI group label p else True

def thresholdCandidate (fair : Bool) (r : Sample → ℝ) (p : Predictor) : Prop :=
  validSoft p ∧ threshold r p ∧ fairness fair p

def rocOptimal (fair : Bool) (r : Sample → ℝ) : Prop :=
  ∀ p, featurePredictor p → fairness fair p →
    ∃ q, thresholdCandidate fair r q ∧ rate q 0 ≤ rate p 0 ∧ rate p 1 ≤ rate q 1

def lossOptimal (fair : Bool) (r : Sample → ℝ) (ell : Bit → Bit → ℝ) : Prop :=
  ∃ q : Predictor, thresholdCandidate fair r q ∧
    ∀ p, featurePredictor p → fairness fair p →
      expectedSoftLoss modelI group label ell q ≤ expectedSoftLoss modelI group label ell p

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  modelI.map combinedI = modelII.map combinedII ∧
  (∀ fair : Bool,
    let r := if fair then adjustedScore else unconstrainedScore
    rocOptimal fair r ∧ ∀ ell : Bit → Bit → ℝ, lossOptimal fair r ell)

end Audit.A3504s8
