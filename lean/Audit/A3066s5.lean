import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3066s5

def PerfectlyCalibrated (μ fp fn : ℝ) : Prop :=
  fn = ((1 - μ) / μ) * fp

def TrivialClassifier (μ fp fn : ℝ) : Prop :=
  fp = μ ∧ fn = 1 - μ

def Cost (a b fp fn : ℝ) : ℝ :=
  a * fp + b * fn

def claim_1 : Prop :=
  ∀ (μ fp fn a b : ℝ),
    0 < μ → μ < 1 →
    0 ≤ a → 0 ≤ b → (a ≠ 0 ∨ b ≠ 0) →
    PerfectlyCalibrated μ fp fn →
    0 ≤ fp → fp ≤ μ →
    Cost a b fp fn ≤ Cost a b μ (1 - μ)

end Audit.A3066s5
