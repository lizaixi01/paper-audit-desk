import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2424s1

def claim_1 : Prop :=
  ∀ (n b Δ : ℕ), 1 ≤ b → b ≤ Δ → n = Δ + 1 + b →
    (n.choose 3 : ℝ) - (n : ℝ) * (b : ℝ) * (Δ : ℝ) / 2 =
      ((Δ + 1).choose 3 : ℝ) + (b.choose 3 : ℝ) - (b : ℝ) * ((Δ : ℝ) + 1 - (b : ℝ)) / 2 ∧
    ((Δ + 1).choose 3 : ℝ) + (b.choose 3 : ℝ) - (b : ℝ) * ((Δ : ℝ) + 1 - (b : ℝ)) / 2 <
      ((Δ + 1).choose 3 : ℝ) + (b.choose 3 : ℝ)

end Audit.A2424s1
