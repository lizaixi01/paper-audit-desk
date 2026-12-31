import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10234s44

noncomputable def paperFX (x : ℝ) : ℝ :=
  Real.exp (-(x ^ 2) / 2)

noncomputable def paperFXY (rho t s : ℝ) : ℝ :=
  Real.exp (-(t ^ 2 + s ^ 2) / 2 - rho * t * s)

noncomputable def paperF (rho : ℝ) : ℝ :=
  ∫ t : ℝ, ∫ s : ℝ,
    (paperFXY rho t s - paperFX t * paperFX s) ^ 2 / (t ^ 2 * s ^ 2)

noncomputable def paperGaussianSeriesTerm (rho : ℝ) (n : ℕ) : ℝ :=
  (((2 : ℝ) ^ (2 * (n + 1)) - 2) / (Nat.factorial (2 * (n + 1)) : ℝ)) *
    rho ^ (2 * n) *
    (∫ t : ℝ, ∫ s : ℝ,
      Real.exp (-(t ^ 2 + s ^ 2)) * (t * s) ^ (2 * n))

noncomputable def paperG (rho : ℝ) : ℝ :=
  ∑' n : ℕ, paperGaussianSeriesTerm rho n

def claim_1 : Prop :=
  ∀ rho : ℝ, |rho| ≤ 1 →
    paperF rho = rho ^ 2 * paperG rho ∧
    (∀ n : ℕ, 0 ≤ paperGaussianSeriesTerm rho n) ∧
    (∀ rho₁ rho₂ : ℝ, |rho₁| ≤ 1 → |rho₂| ≤ 1 → rho₁ ≤ rho₂ →
      paperG rho₁ ≤ paperG rho₂) ∧
    paperG rho ≤ paperG 1

end Audit.A10234s44
