import Mathlib

set_option autoImplicit false

namespace Audit.A1733s1

noncomputable def qPochhammer (a q : ℂ) (n : ℕ) : ℂ :=
  ∏ k ∈ Finset.range n, (1 - a * q ^ k)

noncomputable def qBinom (q : ℂ) (t b : ℤ) : ℂ :=
  if 0 ≤ b ∧ 0 ≤ t - b then
    qPochhammer q q (Int.toNat t) /
      (qPochhammer q q (Int.toNat (t - b)) * qPochhammer q q (Int.toNat b))
  else
    0

def claim_1 : Prop :=
  ∀ (q : ℂ) (m n : ℕ), ‖q‖ < 1 → 0 < m → 0 < n →
    (∑ r ∈ Finset.range (n + 1),
      q ^ (Nat.choose (r + 1) 2) *
        qBinom q (2 * (m : ℤ) + (r : ℤ) - 1) (r : ℤ) *
        qBinom q (2 * (m : ℤ) + 2 * (n : ℤ)) ((n : ℤ) - (r : ℤ)) *
        qBinom (q ^ 2) ((m : ℤ) + (n : ℤ)) (n : ℤ)) =
    (1 - q ^ (n + 1)) *
      qBinom q (2 * (m : ℤ) + 2 * (n : ℤ)) (2 * (n : ℤ) + 1) *
      qBinom q (2 * (n : ℤ) + 1) (n : ℤ)

end Audit.A1733s1
