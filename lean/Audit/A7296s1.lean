import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7296s1

open PowerSeries
open scoped BigOperators

noncomputable def firstNumber (n k : ℕ) (l : ℂ) : ℂ :=
  (n.factorial : ℂ) * coeff n (C (k.factorial : ℂ)⁻¹ * (C l * exp ℂ + 1)^k)

def claim_1 : Prop :=
  ∀ n k : ℕ, 0 < n → ∀ l : ℂ,
    firstNumber n k l = (k.factorial : ℂ)⁻¹ *
      ∑ j ∈ Finset.range (k+1), (k.choose j : ℂ) * (j : ℂ)^n * l^j

end Audit.A7296s1
