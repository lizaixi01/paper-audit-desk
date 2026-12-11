import Mathlib

set_option autoImplicit false

namespace Audit.A1752s1

def claim_1 : Prop :=
  ∀ (y : ℕ → ℝ) (f : ℕ → ℝ) (g : ℕ → ℝ) (s : ℕ → ℝ) (h : ℕ → ℝ),
    (∀ k : ℕ, y (k + 1) = f k * y k + g k) →
    s 0 = 1 →
    (∀ k : ℕ, s (k + 1) = (∏ i ∈ Finset.range (k + 1), f i)⁻¹) →
    (∀ k : ℕ, h k = s (k + 1) * g k) →
    ∀ k : ℕ, y (k + 1) = (y 0 + ∑ i ∈ Finset.range (k + 1), h i) * ∏ j ∈ Finset.range (k + 1), f j

end Audit.A1752s1
