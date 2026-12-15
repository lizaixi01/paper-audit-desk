import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3064s27

noncomputable def y₁ (n k : ℕ) (lam : ℂ) : ℂ :=
  (1 / (Nat.factorial k : ℂ)) *
    ∑ j ∈ Finset.range (k + 1),
      (Nat.choose k j : ℂ) * (j : ℂ) ^ n * lam ^ j

noncomputable def Eneg (n : ℕ) (lam : ℂ) : ℂ :=
  (1 / 2 : ℂ) * y₁ n 1 lam

noncomputable def claim_1 : Prop :=
  ∀ (n k : ℕ) (lam : ℂ), 2 ≤ k →
    y₁ (n + 2) k lam =
      (k : ℂ) * y₁ n k lam + y₁ n (k - 2) lam - y₁ n (k - 1) lam +
        (2 * (k : ℂ)) *
          ∑ l ∈ Finset.range (n + 1),
            (Nat.choose n l : ℂ) * Eneg l lam * y₁ (n - l) k lam

end Audit.A3064s27
