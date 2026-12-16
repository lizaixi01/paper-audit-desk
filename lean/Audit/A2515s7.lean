import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2515s7

open scoped BigOperators

noncomputable def frobeniusGenerating (u t : ℂ) : ℂ :=
  (1 - u) / (Complex.exp t - u)

noncomputable def frobeniusEuler (u : ℂ) (n : ℕ) : ℂ :=
  (deriv^[n] (frobeniusGenerating u) 0) / (n.factorial : ℂ)

noncomputable def frobeniusEulerOrderGenerating (u t : ℂ) (N : ℕ) : ℂ :=
  (frobeniusGenerating u t) ^ N

noncomputable def frobeniusEulerOrder (u : ℂ) (N n : ℕ) : ℂ :=
  (deriv^[n] (frobeniusEulerOrderGenerating u · N) 0) / (n.factorial : ℂ)

noncomputable def frobeniusEulerPolynomialOrder (u x : ℂ) (N n : ℕ) : ℂ :=
  (deriv^[n] (fun t : ℂ => frobeniusEulerOrderGenerating u t N * Complex.exp (x * t)) 0) /
    (n.factorial : ℂ)

def claim_1 : Prop :=
  ∀ (u x : ℂ), u ≠ 1 →
    ∀ (N n : ℕ), 1 ≤ N →
      frobeniusEulerPolynomialOrder u x N n =
        ∑ l ∈ Finset.range (n + 1),
          (Nat.choose n l : ℂ) * x ^ (n - l) * frobeniusEulerOrder u N l

end Audit.A2515s7
