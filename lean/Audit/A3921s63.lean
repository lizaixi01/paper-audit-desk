import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3921s63

open Complex

/-- The cubic root of unity ω = (-1 + √(-3))/2. -/
noncomputable def ω : ℂ := (-1 + Complex.sqrt (-3 : ℂ)) / 2

/-- The function whose Taylor coefficients are the Lehmer-Euler numbers:
    3 / (e^t + e^{ω t} + e^{ω² t}). -/
noncomputable def F (t : ℂ) : ℂ :=
  3 / (Complex.exp t + Complex.exp (ω * t) + Complex.exp (ω ^ 2 * t))

/-- The (n-th) Lehmer-Euler number W_n, defined by
    ∑ W_n t^n / n! = 3 / (e^t + e^{ω t} + e^{ω² t}). -/
noncomputable def W (n : ℕ) : ℂ := iteratedDeriv n F 0

/-- A primitive r-th root of unity ζ_r. -/
noncomputable def ζ (r : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (r : ℂ))

/-- The function defining the generalized Lehmer-Euler numbers of order α:
    (r / ∑_{j=0}^{r-1} e^{ζ^j t})^α. -/
noncomputable def Fg (r α : ℕ) (t : ℂ) : ℂ :=
  ((r : ℂ) / ∑ j ∈ Finset.range r, Complex.exp (ζ r ^ (j : ℕ) * t)) ^ ((α : ℕ) : ℂ)

/-- The generalized Lehmer-Euler number W_{r,n}^{(α)} of order α. -/
noncomputable def Wg (r α n : ℕ) : ℂ := iteratedDeriv n (Fg r α) 0

def claim_1 : Prop := ∀ n : ℕ, W n = Wg 3 1 n

end Audit.A3921s63
