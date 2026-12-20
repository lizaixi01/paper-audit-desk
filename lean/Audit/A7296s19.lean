import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7296s19

open PowerSeries
open scoped BigOperators

noncomputable def evenSum (l : ℂ) : PowerSeries ℂ :=
  C l * exp ℂ + C l⁻¹ * (exp ℂ).rescale (-1) + C 2

noncomputable def secondNumber (n k : ℕ) (l : ℂ) : ℂ :=
  (n.factorial : ℂ) * coeff n (C (((2*k).factorial : ℂ)⁻¹) * (evenSum l)^k)

noncomputable def wNeg (n k : ℕ) (l : ℂ) : ℂ :=
  (n.factorial : ℂ) * coeff n ((evenSum l)^k)

def claim_1 : Prop :=
  ∀ n k : ℕ, ∀ l : ℂ, l ≠ 0 →
    wNeg n k l = ((2*k).factorial : ℂ) * secondNumber n k l

end Audit.A7296s19
