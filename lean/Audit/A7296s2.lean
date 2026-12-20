import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7296s2

open PowerSeries
open scoped BigOperators

noncomputable def evenSum (l : ℂ) : PowerSeries ℂ :=
  C l * exp ℂ + C l⁻¹ * (exp ℂ).rescale (-1) + C 2

noncomputable def secondNumber (n k : ℕ) (l : ℂ) : ℂ :=
  (n.factorial : ℂ) * coeff n (C (((2*k).factorial : ℂ)⁻¹) * (evenSum l)^k)

def claim_1 : Prop :=
  ∀ n k : ℕ, ∀ l : ℂ, l ≠ 0 →
    secondNumber n k l = (((2*k).factorial : ℂ)⁻¹) *
      ∑ j ∈ Finset.range (k+1), (k.choose j : ℂ) * (2 : ℂ)^(k-j) *
        ∑ z ∈ Finset.range (j+1), (j.choose z : ℂ) * ((2*(z : ℂ) - (j : ℂ)))^n * l^(2*(z : ℤ)-(j : ℤ))

end Audit.A7296s2
