import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A1747s2

def g₁ (n : ℕ) : ℚ :=
  1 + 3 * (n : ℚ) + 9 * (n : ℚ)^2

def g₂ (n : ℕ) : ℚ :=
  2 * (n : ℚ) * (1 + 3 * (n : ℚ) + 3 * (n : ℚ)^2)

def g₃ (n : ℕ) : ℚ :=
  (n : ℚ) * (1 + 3 * (n : ℚ) + 6 * (n : ℚ)^2)

def g₄ (n : ℕ) : ℚ :=
  -1 + (n : ℚ) - 6 * (n : ℚ)^2 + 6 * (n : ℚ)^3

def W_O_n (n : ℕ) : ℚ :=
  (4 * g₁ n + 2 * g₂ n + 2 * g₃ n + 2 * g₄ n) / 2

def claim_1 : Prop :=
  ∀ n : ℕ, n ≥ 1 → W_O_n n = 1 + 10 * (n : ℚ) + 21 * (n : ℚ)^2 + 18 * (n : ℚ)^3

end Audit.A1747s2
