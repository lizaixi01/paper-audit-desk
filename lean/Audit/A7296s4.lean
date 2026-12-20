import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7296s4

open PowerSeries
open scoped BigOperators

noncomputable def thirdNumber (n k : ℕ) (l : ℂ) (a b : ℝ) : ℂ :=
  (n.factorial : ℂ) * coeff n
    (C (k.factorial : ℂ)⁻¹ * rescale ((b * (k : ℝ) : ℝ) : ℂ) (exp ℂ) *
      (C l * rescale ((a-b : ℝ) : ℂ) (exp ℂ) + 1)^k)

noncomputable def firstNumber (n k : ℕ) (l : ℂ) : ℂ :=
  (n.factorial : ℂ) * coeff n (C (k.factorial : ℂ)⁻¹ * (C l * exp ℂ + 1)^k)

noncomputable def stirlingSecond (n k : ℕ) : ℂ :=
  (n.factorial : ℂ) * coeff n (C (k.factorial : ℂ)⁻¹ * (exp ℂ - 1)^k)

def claim_1 : Prop :=
  ∀ n k : ℕ, ∀ l : ℂ, ∀ a b : ℝ,
    thirdNumber n k l a b = ∑ j ∈ Finset.range (k+1), ∑ m ∈ Finset.range (n+1),
      (n.choose m : ℂ) * (a : ℂ)^m * (b : ℂ)^(n-m) * firstNumber m j l * stirlingSecond (n-m) (k-j)

end Audit.A7296s4
