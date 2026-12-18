import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3504s7

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal
abbrev Bit := Fin 2

def validFeaturePred {X : Type} [MeasurableSpace X] (p : X → Bit → ℝ) : Prop :=
  Measurable (Function.uncurry p) ∧ ∀ x a, p x a ∈ Set.Icc (0:ℝ) 1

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

def equalOpportunity {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (A Y : Ω → Bit) (p : Ω → ℝ) : Prop :=
  conditionalRate μ A Y p 0 1 = conditionalRate μ A Y p 1 1

noncomputable def expectedSoftLoss {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (A Y : Ω → Bit) (ell : Bit → Bit → ℝ) (p : Ω → ℝ) : ℝ :=
  ∑ b : Bit, ∑ a : Bit, ∑ y : Bit, ell b y * conditionalMass μ A Y p b a y

def posterior {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure Ω) (features : Ω → X) (A Y : Ω → Bit) (R : X → Bit → ℝ) : Prop :=
  validFeaturePred R ∧
  ∀ h : X → Bit → ℝ, validFeaturePred h → ∀ a : Bit,
    ∫ w in {w | A w = a ∧ Y w = 1}, h (features w) a ∂μ =
      ∫ w in {w | A w = a}, h (features w) a * R (features w) a ∂μ

noncomputable def thresholdProbability {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (A Y : Ω → Bit) (r : Ω → ℝ) (t : ℝ) (a y : Bit) : ℝ :=
  μ.real ({w | t < r w} ∩ {w | A w = a ∧ Y w = y}) /
    μ.real {w | A w = a ∧ Y w = y}

noncomputable def conditionalDistance {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (A Y : Ω → Bit) (r s : Ω → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun ay : Bit × Bit =>
    sSup ((fun t : ℝ =>
      |thresholdProbability μ A Y r t ay.1 ay.2 -
        thresholdProbability μ A Y s t ay.1 ay.2|) '' Set.Icc (0:ℝ) 1))

def derivedScore {Ω : Type} [MeasurableSpace Ω] (r : Ω → ℝ)
    (A : Ω → Bit) (p : Ω → ℝ) : Prop :=
  ∃ g : ℝ → Bit → ℝ, validFeaturePred g ∧ ∀ w, p w = g (r w) (A w)

def fairSolution {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure Ω) (features : Ω → X) (A Y : Ω → Bit)
    (r : X → Bit → ℝ) (s : Ω → ℝ) (ell : Bit → Bit → ℝ)
    (fair : (Ω → ℝ) → Prop) : Prop :=
  ∃ (f : X → Bit → ℝ) (p : Ω → ℝ),
    validFeaturePred f ∧ fair (fun w => f (features w) (A w)) ∧
    (∀ g : X → Bit → ℝ, validFeaturePred g →
      fair (fun w => g (features w) (A w)) →
      expectedSoftLoss μ A Y ell (fun w => f (features w) (A w)) ≤
        expectedSoftLoss μ A Y ell (fun w => g (features w) (A w))) ∧
    validSoft p ∧ derivedScore s A p ∧ fair p ∧
    expectedSoftLoss μ A Y ell p ≤
      expectedSoftLoss μ A Y ell (fun w => f (features w) (A w)) +
        2*Real.sqrt 2*conditionalDistance μ A Y s (fun w => r (features w) (A w))

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (Ω X : Type) [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (features : Ω → X) (A Y : Ω → Bit) (r : X → Bit → ℝ)
    (s : Ω → ℝ) (ell : Bit → Bit → ℝ),
    Measurable features → Measurable A → Measurable Y →
    (∀ a y : Bit, 0 < μ.real {w | A w = a ∧ Y w = y}) →
    posterior μ features A Y r → Measurable s → (∀ w, s w ∈ Set.Icc (0:ℝ) 1) →
    (∃ M : ℝ, ∀ b y : Bit, |ell b y| ≤ M) →
    ∀ opportunity : Bool,
      fairSolution μ features A Y r s ell
        (if opportunity then equalOpportunity μ A Y else equalOdds μ A Y)

end Audit.A3504s7
