import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3465s16

noncomputable def claimRHS (k : ℕ) (ξ ε : ℝ) (m d : ℝ) : ℝ :=
  (((k : ℝ) + 1 + 0.5 * ξ) / ((k : ℝ) + 2) - Real.sqrt ε) * d * m - d * (d - 1) / 2

noncomputable def claimM2 (k : ℕ) (ξ ε : ℝ) (m : ℝ) : ℝ :=
  (1 / ((k : ℝ) + 2) - ξ / (20 * ((k : ℝ) + 2) ^ 2) - Real.sqrt ε) * m

def claim_1 : Prop :=
  ∀ (k : ℕ) (ξ ε : ℝ) (m : ℕ),
    3 ≤ k →
    0 < ξ → ξ < 1 / 10 →
    0 < ε → ε < (ξ / (20 * ((k : ℝ) + 2) ^ 2)) ^ 2 →
    Nat.ceil (1 / ε) ≤ m →
    ∀ d₁ d₂ : ℕ,
      claimM2 k ξ ε (m : ℝ) ≤ (d₁ : ℝ) →
      d₁ ≤ d₂ →
      d₂ ≤ m →
      claimRHS k ξ ε (m : ℝ) (d₁ : ℝ) ≤ claimRHS k ξ ε (m : ℝ) (d₂ : ℝ)

end Audit.A3465s16
