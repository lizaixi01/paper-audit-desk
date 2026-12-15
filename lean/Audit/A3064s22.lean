import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3064s22

def y1 (n k : ℕ) : ℚ :=
  (1 / (Nat.factorial k : ℚ)) *
    Finset.sum (Finset.range (k + 1))
      (fun j => (Nat.choose k j : ℚ) * (j : ℚ) ^ n)

def binomMoment (n r : ℕ) : ℚ :=
  (1 / ((2 : ℚ) ^ n)) *
    Finset.sum (Finset.range (n + 1))
      (fun k => (Nat.choose n k : ℚ) * (k : ℚ) ^ r)

def claim_1 : Prop :=
  ∀ n r : ℕ, 2 ≤ n → 0 < r → 1 < r →
    y1 r n = ((2 : ℚ) ^ n) / (Nat.factorial n : ℚ) * binomMoment n r

end Audit.A3064s22
