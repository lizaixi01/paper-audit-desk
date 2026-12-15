import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3064s25

noncomputable def yTwo (n k : ℕ) (lam : ℂ) : ℂ :=
  (1 / (Nat.factorial (2 * k) : ℂ)) *
    ∑ j ∈ Finset.range (k + 1),
      (Nat.choose k j : ℂ) * (2 : ℂ) ^ (k - j) *
        ∑ l ∈ Finset.range (j + 1),
          (Nat.choose j l : ℂ) * ((2 * l : ℕ) - j : ℤ) ^ n *
            lam ^ ((2 * l : ℤ) - j)

noncomputable def eulerStarNegative (n k : ℕ) (lam : ℂ) : ℂ :=
  (1 / (2 : ℂ) ^ k) *
    ∑ j ∈ Finset.range (k + 1),
      (Nat.choose k j : ℂ) * lam ^ ((2 * j : ℤ) - k) *
        ((2 * j : ℤ) - k) ^ n

noncomputable def claim_1 : Prop :=
  ∀ (n k : ℕ) (lam : ℂ),
    yTwo n k lam =
      (2 : ℂ) ^ k / (Nat.factorial (2 * k) : ℂ) *
        ∑ l ∈ Finset.range (k + 1),
          (Nat.choose k l : ℂ) * eulerStarNegative n l lam

end Audit.A3064s25
