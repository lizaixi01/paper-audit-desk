import Mathlib

set_option autoImplicit false

namespace Audit.A2517s1

def stirlingSecondAux : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, m + 1 => (m + 1) * stirlingSecondAux n (m + 1) + stirlingSecondAux n m

def stirlingFirstSigned : ℕ → ℕ → ℤ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, m + 1 => stirlingFirstSigned n m - (n : ℤ) * stirlingFirstSigned n (m + 1)

noncomputable def multipleDegenerateDaehee (lam : ℝ) (k : ℤ) (n : ℕ) : ℝ :=
  (1 / ((n : ℝ) + 1)) * ∑ m ∈ Finset.Icc 1 (n + 1), lam ^ (m - 1) / (m : ℝ) ^ (k - 1) * (stirlingFirstSigned (n + 1) m : ℝ)

def claim_1 : Prop :=
  ∀ n : ℕ, ∀ lam : ℝ, ∀ k : ℤ,
    lam ^ n / (((n : ℝ) + 1) ^ k) =
      (1 / ((n : ℝ) + 1)) * (∑ m ∈ Finset.Icc 1 n, (m : ℝ) * multipleDegenerateDaehee lam k (m - 1) * (stirlingSecondAux (n + 1) m : ℝ)) ∧
    (1 / ((n : ℝ) + 1)) * (∑ m ∈ Finset.Icc 1 n, (m : ℝ) * multipleDegenerateDaehee lam k (m - 1) * (stirlingSecondAux (n + 1) m : ℝ)) =
      (1 / ((n : ℝ) + 1)) * (∑ m ∈ Finset.range n, ((m : ℝ) + 1) * multipleDegenerateDaehee lam k m * (stirlingSecondAux (n + 1) (m + 1) : ℝ))

end Audit.A2517s1
