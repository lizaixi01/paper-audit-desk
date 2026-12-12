import Mathlib

set_option autoImplicit false

namespace Audit.A2532s7

def stirlingFirstSigned : ℕ → ℕ → ℤ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, m + 1 => stirlingFirstSigned n m - (n : ℤ) * stirlingFirstSigned n (m + 1)

def stirlingSecondSigned : ℕ → ℕ → ℤ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, m + 1 => stirlingSecondSigned n m + ((m : ℤ) + 1) * stirlingSecondSigned n (m + 1)

noncomputable def multipleDegenerateDaehee (k : ℤ) (lam : ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ) + 1)⁻¹ * Finset.sum (Finset.Icc 1 (n + 1)) (fun m => lam ^ ((m : ℤ) - 1) / (m : ℝ) ^ (k - 1) * (stirlingFirstSigned (n + 1) m : ℝ))

def claim_1 : Prop :=
  ∀ (n : ℕ) (k : ℤ) (lam : ℝ),
    Finset.sum (Finset.range (n + 1)) (fun m => multipleDegenerateDaehee k lam m * (stirlingSecondSigned n m : ℝ))
      =
    Finset.sum (Finset.range (n + 1)) (fun l => ((n.choose l : ℝ) * lam ^ ((n : ℤ) - (l : ℤ)) * ((bernoulli l : ℚ) : ℝ)) / (((n : ℝ) - (l : ℝ) + 1) ^ k))

end Audit.A2532s7
