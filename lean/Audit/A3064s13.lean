import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3064s13

noncomputable def Fy2 (k : ℕ) (lam : ℂ) (t : ℂ) : ℂ :=
  (1 / (Nat.factorial (2 * k) : ℂ)) *
    (lam * Complex.exp t + lam⁻¹ * Complex.exp (-t) + 2) ^ k

noncomputable def y2 (n k : ℕ) (lam : ℂ) : ℂ :=
  iteratedDeriv n (Fy2 k lam) 0

def claim_1 : Prop :=
  ∀ n k : ℕ,
    (y2 n k 1 =
      (1 / (Nat.factorial (2 * k) : ℂ)) *
        ∑ j ∈ Finset.range (k + 1),
          (Nat.choose k j : ℂ) * 2 ^ (k - j) *
            ∑ l ∈ Finset.range (j + 1),
              (Nat.choose j l : ℂ) * ((2 * l - j : ℤ) : ℂ) ^ (2 * n))
    ∧
    (∑ j ∈ Finset.range (k + 1),
        (Nat.choose k j : ℂ) * 2 ^ (k - j) *
          ∑ l ∈ Finset.range (j + 1),
            (Nat.choose j l : ℂ) * ((2 * l - j : ℤ) : ℂ) ^ (2 * n + 1) = 0)

end Audit.A3064s13
