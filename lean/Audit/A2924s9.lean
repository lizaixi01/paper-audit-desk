import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2924s9

def claim_1 : Prop := ∀ n : ℕ, 10 ^ 60 ≤ n → ∀ B : Finset ℕ, B.card = ⌊(1 / 20 : ℝ) * Real.log (n : ℝ)⌋₊ → (1 / 21 : ℝ) * Real.log (n : ℝ) ≤ (B.card : ℝ)

end Audit.A2924s9
