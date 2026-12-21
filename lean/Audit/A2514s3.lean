import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2514s3

noncomputable def coeffA (p q : ℕ) : ℝ :=
  (-1 : ℝ) ^ (((q : ℤ) - (1 + (-1 : ℤ) ^ p) / 2) / 2) *
    (1 - (-1 : ℝ) ^ (p - q)) *
    ∑ l ∈ Finset.Icc 0 ((p - q - 1) / 2),
      (-1 : ℝ) ^ l * (Nat.choose (p + 1) l : ℝ) *
        ((((p : ℝ) - (q : ℝ) - 1) / 2 - (l : ℝ) + 1) ^ p)

def claim_1 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (∀ x : ℝ, Real.cos x ≠ 0 →
      iteratedDeriv n Real.tan x =
        (1 / (Real.cos x) ^ (n + 1)) *
          ((1 / 2 : ℝ) * (1 + (1 + (-1 : ℝ) ^ n) / 2) *
              coeffA n (((1 + (-1 : ℤ) ^ n) / 2).toNat) *
              Real.sin (((1 + (-1 : ℝ) ^ n) / 2) * x +
                ((1 - (-1 : ℝ) ^ n) / 2) * (Real.pi / 2)) +
            ∑ k ∈ Finset.Icc 1 (((n : ℤ) - 1 - (1 + (-1 : ℤ) ^ n) / 2) / 2).toNat,
              coeffA n (2 * k + ((1 + (-1 : ℤ) ^ n) / 2).toNat) *
                Real.sin ((2 * (k : ℝ) + (1 + (-1 : ℝ) ^ n) / 2) * x +
                  ((1 - (-1 : ℝ) ^ n) / 2) * (Real.pi / 2)))) ∧
    (∀ x : ℝ, Real.sin x ≠ 0 →
      iteratedDeriv n (fun t : ℝ => Real.cos t / Real.sin t) x =
        ((-1 : ℝ) ^ n / (Real.sin x) ^ (n + 1)) *
          ((1 / 2 : ℝ) * (1 + (1 + (-1 : ℝ) ^ n) / 2) *
              coeffA n (((1 + (-1 : ℤ) ^ n) / 2).toNat) *
              Real.cos (((1 + (-1 : ℝ) ^ n) / 2) * x) +
            ∑ k ∈ Finset.Icc 1 (((n : ℤ) - 1 - (1 + (-1 : ℤ) ^ n) / 2) / 2).toNat,
              (-1 : ℝ) ^ k * coeffA n (2 * k + ((1 + (-1 : ℤ) ^ n) / 2).toNat) *
                Real.cos ((2 * (k : ℝ) + (1 + (-1 : ℝ) ^ n) / 2) * x)))

end Audit.A2514s3
