import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s50

def claim_1 : Prop :=
  ∀ (k l Δ n : ℕ), k ≤ l → l ≤ Δ → 1 ≤ n →
    min (Δ : ℝ) (((k : ℝ) - (l : ℝ) + 1 + Real.sqrt (((k : ℝ) - (l : ℝ) + 1)^2 + 4 * (l : ℝ) * ((n : ℝ) - 1))) / 2) ≤
    ((k : ℝ) - (l : ℝ) + Real.sqrt (((k : ℝ) - (l : ℝ))^2 + 4 * (Δ : ℝ) + 4 * (l : ℝ) * ((n : ℝ) - 1))) / 2

end Audit.A3835s50
