import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A6078

def claim_2 : Prop :=
  ∀ (T T0 : ℝ),
    Real.exp 1 ≤ T0 → T0 ≤ T →
    |(((∑ᶠ ρ : ℂ, if riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im < T then (meromorphicOrderAt riemannZeta ρ).untop₀.toNat else 0) : ℕ) : ℝ) -
        (T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi * Real.exp 1)) - 7 / 8| ≤
      0.111 * Real.log T + 0.275 * Real.log (Real.log T) + 2.450 + 0.2 / T0

end Audit.A6078
