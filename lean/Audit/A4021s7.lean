import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4021s7

noncomputable def gammaLambda (lam : ℝ) (s : ℂ) : ℂ :=
  Complex.cpow (lam : ℂ) (-s) * Complex.Gamma s *
    Complex.Gamma (((1 / lam : ℝ) : ℂ) - s) / Complex.Gamma (((1 / lam : ℝ) : ℂ))

noncomputable def middleLine (lam : ℝ) (s : ℂ) : ℂ :=
  (s * Complex.cpow (lam : ℂ) (-s)) / ((lam : ℂ) * (((1 / lam : ℝ) : ℂ) - s - 1)) *
    (Complex.Gamma s * (((1 / lam : ℝ) : ℂ) - s - 1) *
      Complex.Gamma (((1 / lam : ℝ) : ℂ) - s) / Complex.Gamma (((1 / lam : ℝ) : ℂ)))

def claim_1 : Prop :=
  ∀ (lam : ℝ), 0 < lam → lam < 1 →
    ∀ s : ℂ,
      (∀ n : ℕ, s ≠ - (n : ℂ) ∧ s ≠ ((1 / lam : ℝ) : ℂ) + (n : ℂ)) →
      s ≠ ((1 / lam : ℝ) : ℂ) - 1 →
      gammaLambda lam (s + 1) = middleLine lam s

end Audit.A4021s7
