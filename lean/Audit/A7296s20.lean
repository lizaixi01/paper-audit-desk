import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7296s20

open PowerSeries
open scoped BigOperators

noncomputable def evenSum (l : ℂ) : PowerSeries ℂ :=
  C l * exp ℂ + C l⁻¹ * (exp ℂ).rescale (-1)

noncomputable def secondEulerNeg (n k : ℕ) (l : ℂ) : ℂ :=
  (n.factorial : ℂ) * coeff n ((C (2⁻¹ : ℂ) * evenSum l)^k)

noncomputable def wNeg (n k : ℕ) (l : ℂ) : ℂ :=
  (n.factorial : ℂ) * coeff n ((evenSum l + C 2)^k)

def claim_1 : Prop :=
  ∀ n k : ℕ, ∀ l : ℂ, l ≠ 0 →
    secondEulerNeg n k l =
      ∑ m ∈ Finset.range (k+1), (k.choose m : ℂ) * ((2 : ℂ)^m)⁻¹ * wNeg n m l

end Audit.A7296s20
