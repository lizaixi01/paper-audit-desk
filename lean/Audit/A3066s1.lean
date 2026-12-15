import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3066s1

def claim_1 : Prop :=
  ∀ (μ₁ μ₂ fp₁ fn₁ fp₂ fn₂ a₁ b₁ a₂ b₂ a₁' b₁' a₂' b₂' : ℝ),
    (0 < μ₁) → (μ₁ < 1) → (0 < μ₂) → (μ₂ < 1) → (μ₁ ≠ μ₂) →
    (0 ≤ a₁) → (0 ≤ b₁) → (0 ≤ a₂) → (0 ≤ b₂) → (a₁ > 0 ∨ b₁ > 0) → (a₂ > 0 ∨ b₂ > 0) →
    (0 ≤ a₁') → (0 ≤ b₁') → (0 ≤ a₂') → (0 ≤ b₂') → (a₁' > 0 ∨ b₁' > 0) → (a₂' > 0 ∨ b₂' > 0) →
    (fp₁ ≥ 0) → (fn₁ ≥ 0) → (fp₂ ≥ 0) → (fn₂ ≥ 0) →
    fn₁ = (1 - μ₁) / μ₁ * fp₁ →
    fn₂ = (1 - μ₂) / μ₂ * fp₂ →
    a₁ * fp₁ + b₁ * fn₁ = a₂ * fp₂ + b₂ * fn₂ →
    a₁' * fp₁ + b₁' * fn₁ = a₂' * fp₂ + b₂' * fn₂ →
    (a₁ ≠ a₁' ∨ b₁ ≠ b₁' ∨ a₂ ≠ a₂' ∨ b₂ ≠ b₂') →
    fp₁ = 0 ∧ fn₁ = 0 ∧ fp₂ = 0 ∧ fn₂ = 0

end Audit.A3066s1
