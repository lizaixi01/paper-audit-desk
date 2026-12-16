import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2812s10

noncomputable def denumerant (a b n : ℕ) : ℕ :=
  ((Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
    (fun xy => a * xy.1 + b * xy.2 = n)).card

noncomputable def weightedSum (a b p : ℕ) (lambda : ℂ) : ℂ :=
  ∑ n ∈ Finset.range ((p + 1) * a * b + 1),
    if denumerant a b n ≤ p
    then lambda ^ n * (n : ℂ) else 0

noncomputable def zeta5 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 5)

def claim_1 : Prop :=
  (∀ (a b p : ℕ) (lambda : ℂ),
    0 < a → 0 < b → a.gcd b = 1 →
    lambda ≠ 1 → lambda ^ b = 1 →
    weightedSum a b p lambda =
      (a : ℂ) * (b : ℂ) * (((2 * (p : ℂ) + 1) * (a : ℂ) - 1)) /
        (2 * (lambda ^ a - 1)) -
      (a : ℂ) ^ 2 * lambda ^ a / (lambda ^ a - 1) ^ 2 +
      lambda / (lambda - 1) ^ 2) ∧
  weightedSum 7 5 0 zeta5 =
    34 * zeta5 + 2 * zeta5 ^ 2 + 65 * zeta5 ^ 3 + 13 * zeta5 ^ 4 ∧
  weightedSum 7 5 1 zeta5 =
    286 * zeta5 + 156 * zeta5 ^ 2 + 366 * zeta5 ^ 3 +
      216 * zeta5 ^ 4 + 105 ∧
  weightedSum 7 5 2 zeta5 =
    784 * zeta5 + 555 * zeta5 ^ 2 + 912 * zeta5 ^ 3 +
      664 * zeta5 ^ 4 + 455 ∧
  weightedSum 7 5 3 zeta5 =
    1525 * zeta5 + 1199 * zeta5 ^ 2 + 1703 * zeta5 ^ 3 +
      1357 * zeta5 ^ 4 + 1050 ∧
  weightedSum 7 5 4 zeta5 =
    2512 * zeta5 + 2088 * zeta5 ^ 2 + 2733 * zeta5 ^ 3 +
      2293 * zeta5 ^ 4 + 1890 ∧
  weightedSum 7 5 5 zeta5 =
    3744 * zeta5 + 3222 * zeta5 ^ 2 + 4027 * zeta5 ^ 3 +
      3478 * zeta5 ^ 4 + 2975

end Audit.A2812s10
