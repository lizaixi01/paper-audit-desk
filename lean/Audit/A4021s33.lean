import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4021s33

noncomputable def gammaLambda (lam : ℝ) (s : ℂ) : ℂ :=
  Complex.cpow (lam : ℂ) (-s) * Complex.Gamma s *
    Complex.Gamma (((1 / lam : ℝ) : ℂ) - s) / Complex.Gamma (((1 / lam : ℝ) : ℂ))

def claim_1 : Prop :=
  ∀ (lam : ℝ), 0 < lam → lam < 1 →
    ∀ s : ℂ,
      (∀ n : ℕ, s ≠ - (n : ℂ) ∧ s ≠ ((1 / lam : ℝ) : ℂ) + (n : ℂ)) →
      Complex.cpow (lam : ℂ) s * gammaLambda lam s =
        Complex.cpow (lam : ℂ) (((1 / lam : ℝ) : ℂ) - s) *
          gammaLambda lam (((1 / lam : ℝ) : ℂ) - s)

end Audit.A4021s33
