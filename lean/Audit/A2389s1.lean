import Mathlib

set_option autoImplicit false

namespace Audit.A2389s1

def claim_1 : Prop := ∃ R : ℝ → ℝ, ∀ t : ℝ, |t| ≤ 0.1 → (1 + t) ^ ((1 : ℝ) / 2) = 1 + t / 2 + R t ∧ (1 + t) ^ ((1 : ℝ) / 2) ≥ 1 + t / 2 - t ^ 2 / 8

end Audit.A2389s1
