import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3066s12

noncomputable def baseRate (k : ℕ) (G : MeasureTheory.Measure ((Fin k → ℝ) × ℝ)) : ℝ :=
  ∫ z, z.2 ∂G

noncomputable def genFp (k : ℕ) (h : (Fin k → ℝ) → ℝ)
    (G : MeasureTheory.Measure ((Fin k → ℝ) × ℝ)) : ℝ :=
  (∫ z, Set.indicator {z | z.2 = 0} (fun z => h z.1) z ∂G) /
    (G {z | z.2 = 0}).toReal

noncomputable def genFn (k : ℕ) (h : (Fin k → ℝ) → ℝ)
    (G : MeasureTheory.Measure ((Fin k → ℝ) × ℝ)) : ℝ :=
  (∫ z, Set.indicator {z | z.2 = 1} (fun z => 1 - h z.1) z ∂G) /
    (G {z | z.2 = 1}).toReal

def scoreRange (k : ℕ) (h : (Fin k → ℝ) → ℝ) : Prop :=
  ∀ x, h x ∈ Set.Icc (0 : ℝ) 1

noncomputable def perfectlyCalibrated (k : ℕ) (h : (Fin k → ℝ) → ℝ)
    (G : MeasureTheory.Measure ((Fin k → ℝ) × ℝ)) : Prop :=
  ∀ S : Set ℝ, MeasurableSet S →
    ∫ z in {z | h z.1 ∈ S}, z.2 ∂G = ∫ z in {z | h z.1 ∈ S}, h z.1 ∂G

noncomputable def groupCost (k : ℕ) (a b : ℝ) (h : (Fin k → ℝ) → ℝ)
    (G : MeasureTheory.Measure ((Fin k → ℝ) × ℝ)) : ℝ :=
  a * genFp k h G + b * genFn k h G

def trivialClassifier (k : ℕ) (c : ℝ) : (Fin k → ℝ) → ℝ := fun _ => c

noncomputable def claim_1 : Prop :=
  ∀ (k : ℕ) (G₁ G₂ : MeasureTheory.Measure ((Fin k → ℝ) × ℝ))
    (h₁ h₂ : (Fin k → ℝ) → ℝ) (a₁ b₁ a₂ b₂ : ℝ),
    MeasureTheory.IsProbabilityMeasure G₁ →
    MeasureTheory.IsProbabilityMeasure G₂ →
    (∀ᵐ z ∂G₁, z.2 = 0 ∨ z.2 = 1) →
    (∀ᵐ z ∂G₂, z.2 = 0 ∨ z.2 = 1) →
    (∃ s₁ s₂ : Set ((Fin k → ℝ) × ℝ), MeasurableSet s₁ ∧ MeasurableSet s₂ ∧
      Disjoint s₁ s₂ ∧ G₁ s₁ᶜ = 0 ∧ G₂ s₂ᶜ = 0) →
    baseRate k G₁ ≠ baseRate k G₂ →
    0 < baseRate k G₁ ∧ baseRate k G₁ < 1 →
    0 < baseRate k G₂ ∧ baseRate k G₂ < 1 →
    scoreRange k h₁ → scoreRange k h₂ →
    perfectlyCalibrated k h₁ G₁ → perfectlyCalibrated k h₂ G₂ →
    0 ≤ a₁ ∧ 0 ≤ b₁ ∧ (a₁ ≠ 0 ∨ b₁ ≠ 0) →
    0 ≤ a₂ ∧ 0 ≤ b₂ ∧ (a₂ ≠ 0 ∨ b₂ ≠ 0) →
    (∀ h', scoreRange k h' → perfectlyCalibrated k h' G₁ →
      groupCost k a₁ b₁ h₁ G₁ ≤ groupCost k a₁ b₁ h' G₁) →
    (∀ h', scoreRange k h' → perfectlyCalibrated k h' G₂ →
      groupCost k a₂ b₂ h₂ G₂ ≤ groupCost k a₂ b₂ h' G₂) →
    groupCost k a₂ b₂ h₂ G₂ ≤ groupCost k a₁ b₁ h₁ G₁ →
    ((∃ h₂t, scoreRange k h₂t ∧ perfectlyCalibrated k h₂t G₂ ∧
      groupCost k a₁ b₁ h₁ G₁ = groupCost k a₂ b₂ h₂t G₂) ↔
      groupCost k a₁ b₁ h₁ G₁ ≤
        groupCost k a₂ b₂ (trivialClassifier k (baseRate k G₂)) G₂)

end Audit.A3066s12
