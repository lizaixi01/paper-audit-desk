import Mathlib

set_option autoImplicit false

namespace Audit.A2347s1

def stirlingFirstSigned : ℕ → ℕ → ℤ
  | 0, 0 => 1
  | 0, k + 1 => 0
  | n + 1, 0 => 0
  | n + 1, k + 1 => stirlingFirstSigned n k - (n : ℤ) * stirlingFirstSigned n (k + 1)

def stirlingSecondSigned : ℕ → ℕ → ℤ
  | 0, 0 => 1
  | 0, k + 1 => 0
  | n + 1, 0 => 0
  | n + 1, k + 1 => stirlingSecondSigned n k + ((k : ℤ) + 1) * stirlingSecondSigned n (k + 1)

noncomputable def multipleDegenerateDaehee (lam : ℝ) (k : ℤ) (n : ℕ) : ℝ :=
  (1 / ((n : ℝ) + 1)) * ∑ m ∈ Finset.Icc 1 (n + 1), lam ^ (m - 1) / (m : ℝ) ^ (k - 1) * (stirlingFirstSigned (n + 1) m : ℝ)

def claim_1 : Prop :=
  ∀ (lam : ℝ) (k : ℤ) (n : ℕ),
    lam ^ n / ((n : ℝ) + 1) ^ k =
      ((1 / ((n : ℝ) + 1)) * ∑ m ∈ Finset.Icc 1 n, (m : ℝ) * multipleDegenerateDaehee lam k (m - 1) * (stirlingSecondSigned (n + 1) m : ℝ)) ∧
    ((1 / ((n : ℝ) + 1)) * ∑ m ∈ Finset.Icc 1 n, (m : ℝ) * multipleDegenerateDaehee lam k (m - 1) * (stirlingSecondSigned (n + 1) m : ℝ)) =
      ((1 / ((n : ℝ) + 1)) * ∑ m ∈ Finset.range n, ((m : ℝ) + 1) * multipleDegenerateDaehee lam k m * (stirlingSecondSigned (n + 1) (m + 1) : ℝ))

end Audit.A2347s1
