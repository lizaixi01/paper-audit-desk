import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3066s10

def PerfectlyCalibrated {C : Type*} (calibration : C → Prop) (h : C) : Prop :=
  calibration h

def EqualCost {C₁ C₂ : Type*} (cost₁ : C₁ → ℝ) (cost₂ : C₂ → ℝ)
    (h₁ : C₁) (h₂ : C₂) : Prop :=
  cost₁ h₁ = cost₂ h₂

def RateOptimal {C₁ C₂ : Type*} (calibration₁ : C₁ → Prop)
    (calibration₂ : C₂ → Prop) (cost₁ : C₁ → ℝ) (cost₂ : C₂ → ℝ)
    (fp₁ fn₁ : C₁ → ℝ) (fp₂ fn₂ : C₂ → ℝ) (h₁ : C₁) (h₂ : C₂) : Prop :=
  ∀ (k₁ : C₁) (k₂ : C₂),
    calibration₁ k₁ →
    calibration₂ k₂ →
    EqualCost cost₁ cost₂ k₁ k₂ →
    fp₁ h₁ ≤ fp₁ k₁ ∧ fn₁ h₁ ≤ fn₁ k₁ ∧ fp₂ h₂ ≤ fp₂ k₂ ∧ fn₂ h₂ ≤ fn₂ k₂

def claim_1 : Prop :=
  ∀ {C₁ C₂ : Type*} (calibration₁ : C₁ → Prop) (calibration₂ : C₂ → Prop)
    (cost₁ : C₁ → ℝ) (cost₂ : C₂ → ℝ)
    (fp₁ fn₁ : C₁ → ℝ) (fp₂ fn₂ : C₂ → ℝ)
    (produces : C₁ → C₂ → C₂ → Prop),
    ∀ (h₁ : C₁) (h₂ fair₂ : C₂),
      PerfectlyCalibrated calibration₁ h₁ →
      PerfectlyCalibrated calibration₂ h₂ →
      PerfectlyCalibrated calibration₂ fair₂ →
      EqualCost cost₁ cost₂ h₁ fair₂ →
      produces h₁ h₂ fair₂ →
      RateOptimal calibration₁ calibration₂ cost₁ cost₂ fp₁ fn₁ fp₂ fn₂ h₁ fair₂

end Audit.A3066s10
