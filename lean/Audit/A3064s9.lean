import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3064s9

noncomputable def Fy2 (k : ℕ) (lam t : ℂ) : ℂ :=
  (lam * Complex.exp t + lam⁻¹ * Complex.exp (-t) + 2) ^ k / (Nat.factorial (2 * k) : ℂ)

noncomputable def y2 (n k : ℕ) (lam : ℂ) : ℂ :=
  iteratedDeriv n (fun t => Fy2 k lam t) 0 / (Nat.factorial n : ℂ)

def claim_1 : Prop :=
  ∀ (n k : ℕ) (lam : ℂ), lam ≠ 0 →
    y2 n k lam =
      (1 / (Nat.factorial (2 * k) : ℂ)) *
        ∑ j ∈ Finset.range (k + 1),
          (Nat.choose k j : ℂ) * (2 : ℂ) ^ (k - j) *
            ∑ l ∈ Finset.range (j + 1),
              (Nat.choose j l : ℂ) * ((2 : ℂ) * (l : ℂ) - (j : ℂ)) ^ n *
                lam ^ ((2 : ℤ) * (l : ℤ) - (j : ℤ))

end Audit.A3064s9
