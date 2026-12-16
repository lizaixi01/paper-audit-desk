import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3006s14

noncomputable def turanEdges (n : ℕ) : ℕ := ⌊(n : ℝ)^2 / 4⌋₊

def claim_1 : Prop :=
  ∀ k a b : ℕ,
    2 ≤ k → 2 * k + 1 ≤ a → 2 ≤ b →
    (turanEdges a : ℝ) + (turanEdges b : ℝ) ≤ (a : ℝ)^2 / 4 + (b : ℝ)^2 / 4 ∧
    (a : ℝ)^2 / 4 + (b : ℝ)^2 / 4 <
      (⌊(((a + b - 1 : ℕ) : ℝ)^2 / 4)⌋₊ : ℝ) ∧
    (⌊(((a + b - 1 : ℕ) : ℝ)^2 / 4)⌋₊ : ℝ) = turanEdges (a + b - 1)

end Audit.A3006s14
