import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3064s18

noncomputable def y1 (n k : ℕ) (lam : ℂ) : ℂ :=
  (1 / (Nat.factorial k : ℂ)) *
    ∑ j ∈ Finset.range (k + 1), (k.choose j : ℂ) * (j : ℂ) ^ n * lam ^ j

noncomputable def lucasOrder (a b : ℝ) (k n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1),
    (k.choose j : ℝ) * ((j : ℝ) * a + ((k : ℝ) - (j : ℝ)) * b) ^ n

noncomputable def fibSeq (a b : ℝ) (m : ℤ) : ℝ :=
  (a ^ m - b ^ m) / (a - b)

noncomputable def claim_1 : Prop :=
  ∀ (a b c : ℝ), a + b = 1 → a * b = -1 → (a - b) / 2 = c → c = Real.sqrt 5 / 2 →
    ∀ (n k : ℕ), (lucasOrder a b k n : ℂ) =
      (Nat.factorial k : ℂ) *
        ∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℂ) * (2 * (c : ℂ)) ^ (n - j) * y1 (n - j) k 1 *
            ((fibSeq a b (j : ℤ) : ℂ) * ((a : ℂ) - 2 * (c : ℂ) * (k : ℂ) ^ j) +
              (fibSeq a b ((j : ℤ) - 1) : ℂ))

end Audit.A3064s18
