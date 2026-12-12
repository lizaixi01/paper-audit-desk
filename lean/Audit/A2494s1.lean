import Mathlib

set_option autoImplicit false

namespace Audit.A2494s1

noncomputable def fallingFactorial (n : ℕ) : Polynomial ℝ :=
  ∏ i ∈ Finset.range n, (Polynomial.X - Polynomial.C (i : ℝ))

noncomputable def stirlingFirstSigned (n l : ℕ) : ℝ :=
  (fallingFactorial n).coeff l

noncomputable def multipleDegenerateDaehee (n : ℕ) (lam : ℝ) (k : ℤ) : ℝ :=
  (1 / ((n : ℝ) + 1)) *
    ∑ m ∈ Finset.Icc 1 (n + 1),
      lam ^ (m - 1) / (m : ℝ) ^ (k - 1) * stirlingFirstSigned (n + 1) m

def claim_1 : Prop :=
  ∀ (n : ℕ) (k : ℤ) (lam : ℝ),
    lam ^ n / ((n : ℝ) + 1) ^ k =
      (1 / ((n : ℝ) + 1)) *
        ∑ m ∈ Finset.Icc 1 n,
          (m : ℝ) * multipleDegenerateDaehee (m - 1) lam k *
            (Nat.stirlingSecond (n + 1) m : ℝ)
    ∧
    (1 / ((n : ℝ) + 1)) *
        ∑ m ∈ Finset.Icc 1 n,
          (m : ℝ) * multipleDegenerateDaehee (m - 1) lam k *
            (Nat.stirlingSecond (n + 1) m : ℝ) =
      (1 / ((n : ℝ) + 1)) *
        ∑ m ∈ Finset.range n,
          ((m : ℝ) + 1) * multipleDegenerateDaehee m lam k *
            (Nat.stirlingSecond (n + 1) (m + 1) : ℝ)

end Audit.A2494s1
