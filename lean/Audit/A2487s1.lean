import Mathlib

set_option autoImplicit false

namespace Audit.A2487s1

noncomputable def tangentNumber (n : ℕ) : ℝ := iteratedDeriv n Real.tan 0

def claim_1 : Prop :=
  ∀ m : ℕ, 1 ≤ m →
    (tangentNumber (2 * m - 1) =
      (∑ k ∈ Finset.Icc 0 (m - 1),
        (-1 : ℝ) ^ k * (Nat.choose (2 * m) k : ℝ) * ((m : ℝ) - (k : ℝ)) ^ (2 * m - 1)) +
      2 * (∑ k ∈ Finset.Icc 1 (m - 1),
        (-1 : ℝ) ^ k * (∑ ℓ ∈ Finset.Icc 0 (m - k - 1),
          (-1 : ℝ) ^ ℓ * (Nat.choose (2 * m) ℓ : ℝ) *
            ((m : ℝ) - (k : ℝ) - (ℓ : ℝ)) ^ (2 * m - 1)))) ∧
    (tangentNumber (2 * m - 1) =
      (-1 : ℝ) ^ m * (∑ ℓ ∈ Finset.Icc 1 (2 * m),
        (-1 : ℝ) ^ ℓ * (1 / (2 : ℝ) ^ ℓ) *
          (1 / (ℓ : ℝ) - 1 / ((m : ℝ) + 1)) *
          (Nat.choose (2 * m + 1) ℓ : ℝ) *
          (∑ q ∈ Finset.Icc 0 ℓ,
            (Nat.choose ℓ q : ℝ) * (2 * (q : ℝ) - (ℓ : ℝ)) ^ (2 * m)))) ∧
    (tangentNumber (2 * m + 1) =
      ∑ k ∈ Finset.Icc 1 m,
        (Nat.choose (2 * m) (2 * k - 1) : ℝ) *
          tangentNumber (2 * k - 1) * tangentNumber (2 * (m - k) + 1))

end Audit.A2487s1
