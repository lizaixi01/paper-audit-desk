import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3066s8

def PerfectCalibration (μ fp fn : ℝ) : Prop :=
  0 ≤ fp ∧ 0 ≤ fn ∧ fn = (1 - μ) / μ * fp

def CostValue (a b fp fn : ℝ) : ℝ :=
  a * fp + b * fn

def CostCoeffs (a b : ℝ) : Prop :=
  0 ≤ a ∧ 0 ≤ b ∧ (a ≠ 0 ∨ b ≠ 0)

def BaseRate (μ : ℝ) : Prop :=
  0 < μ ∧ μ < 1

def claim_1 : Prop :=
  ∀ (μ a b fp₁ fn₁ fp₂ fn₂ : ℝ),
    BaseRate μ →
    CostCoeffs a b →
    PerfectCalibration μ fp₁ fn₁ →
    PerfectCalibration μ fp₂ fn₂ →
    CostValue a b fp₁ fn₁ ≤ CostValue a b fp₂ fn₂ →
    fp₁ ≤ fp₂ ∧ fn₁ ≤ fn₂ ∧
    (fp₁ = fp₂ ∧ fn₁ = fn₂ → CostValue a b fp₁ fn₁ = CostValue a b fp₂ fn₂)

end Audit.A3066s8
