import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4021s19

noncomputable def gammaLambda (lam : ℝ) (s : ℂ) : ℂ :=
  Complex.cpow (lam : ℂ) (-s) * Complex.Gamma s *
    Complex.Gamma (((1 / lam : ℝ) : ℂ) - s) / Complex.Gamma (((1 / lam : ℝ) : ℂ))

def claim_1 : Prop :=
  ∀ (lam : ℝ), 0 < lam → lam < 1 →
    ∀ z : ℂ,
      (∀ n : ℕ, z ≠ - (n : ℂ) ∧ z ≠ ((1 / lam : ℝ) : ℂ) + (n : ℂ)) →
      Filter.Tendsto
        (fun m : ℕ =>
          Complex.cpow (lam : ℂ) z * z * (((1 / lam : ℝ) : ℂ) - z) *
            Complex.Gamma (((1 / lam : ℝ) : ℂ)) *
            (Complex.cpow (m : ℂ) (-((1 / lam : ℝ) : ℂ)) *
              ∏ n ∈ Finset.range m,
                (1 + z / ((n : ℂ) + 1)) *
                  (1 + ((((1 / lam : ℝ) : ℂ) - z) / ((n : ℂ) + 1)))))
        Filter.atTop (nhds ((gammaLambda lam z)⁻¹))

end Audit.A4021s19
