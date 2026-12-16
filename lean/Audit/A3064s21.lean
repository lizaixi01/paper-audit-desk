import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3064s21

noncomputable def centralFactorialT (n k : ℕ) : ℂ :=
  iteratedDeriv (2 * n)
    (fun t : ℂ => (Complex.exp t + Complex.exp (-t) - 2) ^ k / (Nat.factorial (2 * k) : ℂ)) 0

noncomputable def y2 (n k : ℕ) (lam : ℂ) : ℂ :=
  iteratedDeriv n
    (fun t : ℂ => (lam * Complex.exp t + lam⁻¹ * Complex.exp (-t) + 2) ^ k / (Nat.factorial (2 * k) : ℂ)) 0

def claim_1 : Prop :=
  ∀ n k : ℕ, centralFactorialT n k =
    (2 : ℂ) ^ (-(n : ℤ)) * (Nat.factorial (2 * k) : ℂ) *
      ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℂ) * y2 j k 1 * centralFactorialT (n - j) k

end Audit.A3064s21
