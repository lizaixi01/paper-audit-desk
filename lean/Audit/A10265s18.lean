import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10265s18

def scalarFlow (τ s : ℝ) (a b : ℝ → ℝ) : Prop :=
  ∀ t : ℝ,
    HasDerivAt a (b t * (s - a t * b t) / τ) t ∧
    HasDerivAt b (a t * (s - a t * b t) / τ) t

def fixedMode (τ s a b : ℝ) : Prop :=
  b * (s - a * b) / τ = 0 ∧ a * (s - a * b) / τ = 0

def claim_1 : Prop :=
  ∀ τ s : ℝ, 0 < τ → 0 < s →
    (∀ a b : ℝ,
      fixedMode τ s a b ↔ ((a = 0 ∧ b = 0) ∨ a * b = s))
    ∧ (∀ a b : ℝ → ℝ,
      scalarFlow τ s a b →
        ∀ t : ℝ,
          a t ^ 2 - b t ^ 2 = a 0 ^ 2 - b 0 ^ 2)
    ∧ (∀ a b : ℝ → ℝ,
      scalarFlow τ s a b →
        (a 0 ^ 2 - b 0 ^ 2 ≠ 0 ∨ 0 < a 0 * b 0) →
          Filter.Tendsto (fun t : ℝ => a t * b t) Filter.atTop (nhds s))
    ∧ (∀ a b : ℝ → ℝ,
      scalarFlow τ s a b →
        ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t₂ →
          (a 0 * b 0 < s → a t₁ * b t₁ ≤ a t₂ * b t₂) ∧
          (s < a 0 * b 0 → a t₂ * b t₂ ≤ a t₁ * b t₁) ∧
          (a 0 * b 0 = s → ∀ t : ℝ, a t * b t = s))
    ∧ (∀ a b : ℝ → ℝ,
      scalarFlow τ s a b →
        ((Filter.Tendsto a Filter.atTop (nhds 0) ∧
          Filter.Tendsto b Filter.atTop (nhds 0)) ↔
            a 0 + b 0 = 0))
    ∧ (∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ →
        ∃ a b : ℝ → ℝ,
          scalarFlow τ s a b ∧
          a 0 ^ 2 + b 0 ^ 2 < δ ^ 2 ∧
          ∃ t : ℝ, 0 < t ∧ ε ^ 2 ≤ a t ^ 2 + b t ^ 2)

end Audit.A10265s18
