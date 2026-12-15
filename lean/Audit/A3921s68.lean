import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3921s68

noncomputable def omegaC : ℂ := (-1 + Complex.sqrt (-3)) / 2

-- Lehmer–Euler numbers W_n, defined by the generating function
-- sum_{n>=0} W_n t^n / n! = 3 / (e^t + e^{omega t} + e^{omega^2 t})
noncomputable def Wn (n : ℕ) : ℂ :=
  deriv^[n] (fun t : ℂ =>
    3 / (Complex.exp t + Complex.exp (omegaC * t) + Complex.exp (omegaC ^ 2 * t))) 0

-- inner sum over i1 + i2 + i3 = k, i1, i2, i3 >= 0
noncomputable def innerSum (n k : ℕ) : ℂ :=
  ∑ i1 ∈ Finset.range (k + 1), ∑ i2 ∈ Finset.range (k + 1),
    if i1 + i2 ≤ k then
      (k.factorial : ℂ) / ((i1.factorial : ℂ) * (i2.factorial : ℂ) * ((k - i1 - i2).factorial : ℂ))
        * ((i1 : ℂ) + (i2 : ℂ) * omegaC + ((k - i1 - i2 : ℕ) : ℂ) * omegaC ^ 2) ^ n
    else 0

def claim_1 : Prop :=
  ∀ (α n : ℕ), 1 ≤ α →
    Wn n =
      ∑ k ∈ Finset.range (n + 1),
        ((-1 : ℂ) / 3) ^ k * ((α + n).choose (n - k) : ℂ) * ((α + k - 1).choose k : ℂ)
          * innerSum n k

end Audit.A3921s68
