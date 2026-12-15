import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3064s16

noncomputable def yOne1 (n k : ℕ) : ℂ :=
  (Nat.factorial k : ℂ)⁻¹ * ∑ j ∈ Finset.range (k + 1),
    (Nat.choose k j : ℂ) * (j : ℂ) ^ n

noncomputable def yTwo1 (n k : ℕ) : ℂ :=
  (Nat.factorial (2 * k) : ℂ)⁻¹ * ∑ j ∈ Finset.range (k + 1),
    (Nat.choose k j : ℂ) * (2 : ℂ) ^ (k - j) *
    ∑ l ∈ Finset.range (j + 1),
      (Nat.choose j l : ℂ) * ((2 * l - j : ℤ) : ℂ) ^ n

def claim_1 : Prop :=
  ∀ n k : ℕ,
    yOne1 n (2 * k) =
      ∑ j ∈ Finset.range (n / 2 + 1),
        (Nat.choose n (2 * j) : ℂ) * (k : ℂ) ^ (n - 2 * j) * yTwo1 j k

end Audit.A3064s16
