import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7296s7

open PowerSeries
open scoped BigOperators

noncomputable def thirdNumber (n k : ℕ) (l : ℂ) (a b : ℝ) : ℂ :=
  (n.factorial : ℂ) * coeff n
    (C (k.factorial : ℂ)⁻¹ * rescale ((b * (k : ℝ) : ℝ) : ℂ) (exp ℂ) *
      (C l * rescale ((a-b : ℝ) : ℂ) (exp ℂ) + 1)^k)

noncomputable def firstNumber (n k : ℕ) (l : ℂ) : ℂ :=
  (n.factorial : ℂ) * coeff n (C (k.factorial : ℂ)⁻¹ * (C l*exp ℂ+1)^k)

noncomputable def arrayNumber (n k : ℕ) (x : ℝ) : ℂ :=
  (n.factorial : ℂ) * coeff n
    (C (k.factorial : ℂ)⁻¹ * rescale (x : ℂ) (exp ℂ) * (exp ℂ - 1)^k)

def claim_1 : Prop :=
  ∀ n k : ℕ, ∀ l : ℂ, ∀ a b : ℝ, a ≠ b →
    thirdNumber n k (-l^2) a b =
      (-1 : ℂ)^k * (k.factorial : ℂ) * (((a-b)/2 : ℝ) : ℂ)^n *
        ∑ j ∈ Finset.range (n+1), (n.choose j : ℂ) * firstNumber n j l * arrayNumber (n-j) k (b/(a-b))

end Audit.A7296s7
