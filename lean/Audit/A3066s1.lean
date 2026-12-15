import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3066s1

noncomputable def grpLaw {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : MeasureTheory.Measure Ω) (G : Set Ω) : MeasureTheory.Measure Ω :=
  (ℙ G)⁻¹ • ℙ.restrict G

noncomputable def baseRate {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : MeasureTheory.Measure Ω) (G : Set Ω) (Y : Ω → ℝ) : ℝ :=
  ∫ ω, Y ω ∂(grpLaw ℙ G)

noncomputable def fpRate {Ω X : Type*} [MeasurableSpace Ω]
    (ℙ : MeasureTheory.Measure Ω) (G : Set Ω) (feat : Ω → X) (Y : Ω → ℝ)
    (h : X → ℝ) : ℝ :=
  ∫ ω, h (feat ω) ∂(grpLaw (grpLaw ℙ G) {ω | Y ω = 0})

noncomputable def fnRate {Ω X : Type*} [MeasurableSpace Ω]
    (ℙ : MeasureTheory.Measure Ω) (G : Set Ω) (feat : Ω → X) (Y : Ω → ℝ)
    (h : X → ℝ) : ℝ :=
  ∫ ω, (1 - h (feat ω)) ∂(grpLaw (grpLaw ℙ G) {ω | Y ω = 1})

def IsPerfectlyCalibrated {Ω X : Type*} [MeasurableSpace Ω]
    (ℙ : MeasureTheory.Measure Ω) (G : Set Ω) (feat : Ω → X) (Y : Ω → ℝ)
    (h : X → ℝ) : Prop :=
  ∀ p ∈ Set.Icc (0 : ℝ) 1,
    (∫ ω in {ω | h (feat ω) = p}, Y ω ∂(grpLaw ℙ G))
      = p * (grpLaw ℙ G {ω | h (feat ω) = p}).toReal

def IsPerfectClassifier {Ω X : Type*} [MeasurableSpace Ω]
    (ℙ : MeasureTheory.Measure Ω) (G : Set Ω) (feat : Ω → X) (Y : Ω → ℝ)
    (h : X → ℝ) : Prop :=
  fpRate ℙ G feat Y h = 0 ∧ fnRate ℙ G feat Y h = 0

def claim_1 : Prop :=
  ∀ (k : ℕ) (Ω : Type) [MeasurableSpace Ω]
    (ℙ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure ℙ]
    (feat : Ω → (Fin k → ℝ)) (Y : Ω → ℝ) (G₁ G₂ : Set Ω),
    Disjoint G₁ G₂ →
    (∀ ω, Y ω = 0 ∨ Y ω = 1) →
    ∀ (h₁ h₂ : (Fin k → ℝ) → ℝ),
    (∀ x, h₁ x ∈ Set.Icc (0 : ℝ) 1) →
    (∀ x, h₂ x ∈ Set.Icc (0 : ℝ) 1) →
    IsPerfectlyCalibrated ℙ G₁ feat Y h₁ →
    IsPerfectlyCalibrated ℙ G₂ feat Y h₂ →
    ∀ (a₁ b₁ a₂ b₂ a₁' b₁' a₂' b₂' : ℝ),
    0 ≤ a₁ → 0 ≤ b₁ → 0 ≤ a₂ → 0 ≤ b₂ →
    0 ≤ a₁' → 0 ≤ b₁' → 0 ≤ a₂' → 0 ≤ b₂' →
    (a₁ ≠ 0 ∨ b₁ ≠ 0) → (a₂ ≠ 0 ∨ b₂ ≠ 0) →
    (a₁' ≠ 0 ∨ b₁' ≠ 0) → (a₂' ≠ 0 ∨ b₂' ≠ 0) →
    a₁ * fpRate ℙ G₁ feat Y h₁ + b₁ * fnRate ℙ G₁ feat Y h₁
      = a₂ * fpRate ℙ G₂ feat Y h₂ + b₂ * fnRate ℙ G₂ feat Y h₂ →
    baseRate ℙ G₁ Y ≠ baseRate ℙ G₂ Y →
    a₁' * fpRate ℙ G₁ feat Y h₁ + b₁' * fnRate ℙ G₁ feat Y h₁
      = a₂' * fpRate ℙ G₂ feat Y h₂ + b₂' * fnRate ℙ G₂ feat Y h₂ →
    (¬ ∃ c : ℝ, 0 < c ∧ a₁' = c * a₁ ∧ b₁' = c * b₁ ∧ a₂' = c * a₂ ∧ b₂' = c * b₂) →
    IsPerfectClassifier ℙ G₁ feat Y h₁ ∧ IsPerfectClassifier ℙ G₂ feat Y h₂

end Audit.A3066s1
