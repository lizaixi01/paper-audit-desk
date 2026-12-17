import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4021s18

noncomputable def gammaLambda (lam : ℝ) (s : ℂ) : ℂ :=
  Complex.cpow (lam : ℂ) (-s) * Complex.Gamma s *
    Complex.Gamma (((1 / lam : ℝ) : ℂ) - s) / Complex.Gamma (((1 / lam : ℝ) : ℂ))

noncomputable def prodOne (f : ℕ → ℂ) (m : ℕ) : ℂ :=
  ∏ i ∈ Finset.range m, f (i + 1)

noncomputable def wTerm (z : ℂ) (n : ℕ) : ℂ :=
  (1 + z / (n : ℂ)) * Complex.exp (-(z / (n : ℂ)))

noncomputable def eulerC : ℂ := (Real.eulerMascheroniConstant : ℂ)

def claim_1 : Prop :=
  ∀ (lam : ℝ), 0 < lam → lam < 1 →
    ∀ z : ℂ,
      (∀ n : ℕ, z ≠ - (n : ℂ) ∧ z ≠ ((1 / lam : ℝ) : ℂ) + (n : ℂ)) →
      (gammaLambda lam z)⁻¹ =
        Complex.cpow (lam : ℂ) z * Complex.Gamma (((1 / lam : ℝ) : ℂ)) *
          (Complex.Gamma z)⁻¹ * (Complex.Gamma (((1 / lam : ℝ) : ℂ) - z))⁻¹ ∧
      Filter.Tendsto
        (fun m : ℕ =>
          Complex.cpow (lam : ℂ) z * Complex.Gamma (((1 / lam : ℝ) : ℂ)) *
            (z * Complex.exp (eulerC * z) * prodOne (wTerm z) m) *
            (((((1 / lam : ℝ) : ℂ) - z) *
              Complex.exp (eulerC * (((1 / lam : ℝ) : ℂ) - z)) *
              prodOne (wTerm (((1 / lam : ℝ) : ℂ) - z)) m)))
        Filter.atTop (nhds ((gammaLambda lam z)⁻¹)) ∧
      Filter.Tendsto
        (fun m : ℕ =>
          Complex.cpow (lam : ℂ) z * Complex.Gamma (((1 / lam : ℝ) : ℂ)) *
            z * ((((1 / lam : ℝ) : ℂ)) - z) * Complex.exp (eulerC / (lam : ℂ)) *
            prodOne (fun n : ℕ =>
              Complex.exp (-((((1 / lam : ℝ) : ℂ)) / (n : ℂ))) *
                (1 + z / (n : ℂ)) * (1 + ((((1 / lam : ℝ) : ℂ) - z) / (n : ℂ)))) m)
        Filter.atTop (nhds ((gammaLambda lam z)⁻¹))

end Audit.A4021s18
