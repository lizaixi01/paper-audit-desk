import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3064s16

noncomputable def Fy1 (k : ℕ) (lam : ℂ) (t : ℂ) : ℂ :=
  (lam * Complex.exp t + 1) ^ k / (Nat.factorial k : ℂ)

noncomputable def Fy2 (k : ℕ) (lam : ℂ) (t : ℂ) : ℂ :=
  (lam * Complex.exp t + lam⁻¹ * Complex.exp (-t) + 2) ^ k / (Nat.factorial (2 * k) : ℂ)

noncomputable def y1 (n k : ℕ) (lam : ℂ) : ℂ :=
  iteratedDeriv n (Fy1 k lam) 0

noncomputable def y2 (n k : ℕ) (lam : ℂ) : ℂ :=
  iteratedDeriv n (Fy2 k lam) 0

def claim_1 : Prop :=
  ∀ n k : ℕ, y1 n (2 * k) 1 =
    ∑ j ∈ Finset.range (n / 2 + 1),
      (Nat.choose n (2 * j) : ℂ) * (k : ℂ) ^ (n - 2 * j) * y2 j k 1

end Audit.A3064s16
