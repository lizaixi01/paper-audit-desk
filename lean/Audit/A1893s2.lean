import Mathlib

set_option autoImplicit false

namespace Audit.A1893s2

noncomputable def tangentNumber (n : ℕ) : ℝ :=
  iteratedDeriv n Real.tan 0

def claim_1 : Prop :=
  ∀ m : ℕ, 0 < m →
    tangentNumber (2 * m - 1) =
      (-1 : ℝ) ^ m *
        Finset.sum (Finset.Icc 1 (2 * m)) (fun ℓ =>
          (-1 : ℝ) ^ ℓ * (1 / (2 : ℝ) ^ ℓ) *
            ((1 : ℝ) / (ℓ : ℝ) - 1 / ((m : ℝ) + 1)) *
            (Nat.choose (2 * m + 1) ℓ : ℝ) *
            Finset.sum (Finset.Icc 0 ℓ) (fun q =>
              (Nat.choose ℓ q : ℝ) * ((2 * (q : ℝ) - (ℓ : ℝ)) ^ (2 * m))))

end Audit.A1893s2
