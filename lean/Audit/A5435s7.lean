import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5435s7

def claim_1 : Prop :=
  ∀ θ : ℝ, 0 < θ → ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ A : ℝ, A₀ ≤ A →
    ∀ L S k d : ℕ, 0 < L → 0 < S → 3 ≤ k →
    A * (L : ℝ)^((3 : ℝ)/2) / (k : ℝ)^2 + (L : ℝ) / k ≤ S →
    (d : ℝ) ≤ θ * (L : ℝ)^2 / S / (k : ℝ)^3 →
    (d : ℝ) ≤ (1 / 10000 : ℝ) * (L : ℝ)^((1 : ℝ)/2)

end Audit.A5435s7
