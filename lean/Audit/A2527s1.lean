import Mathlib

set_option autoImplicit false

namespace Audit.A2527s1

noncomputable def stirlingSecondR (n k : ℕ) : ℝ :=
  (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ (k - j) * (Nat.choose k j : ℝ) * (j : ℝ) ^ n) / (Nat.factorial k : ℝ)

noncomputable def bStarOrd (n : ℕ) (y : ℝ) : ℝ :=
  iteratedDeriv n (fun t : ℝ => if t = 0 then (1 / 2 : ℝ) else (t / (Real.exp t - Real.exp (-t))) * Real.exp (y * t)) 0

noncomputable def bSecondKind (n : ℕ) (lam x : ℝ) (r : ℕ) : ℝ :=
  iteratedDeriv n (fun t : ℝ => if t = 0 then (1 : ℝ) else ((t / (((1 + t) ^ lam - 1) / lam)) ^ r) * (1 + t) ^ x) 0

noncomputable def bStarSecond (n : ℕ) (lam x : ℝ) : ℝ :=
  iteratedDeriv n (fun t : ℝ => if t = 0 then (2 : ℝ) else (((1 + t) - (1 + t)⁻¹) / (((1 + t) ^ lam - 1) / lam)) * (1 + t) ^ x) 0

def claim_1 : Prop :=
  (∀ (lam x : ℝ), lam ≠ 0 → ∀ n : ℕ,
    bStarSecond n lam x = bSecondKind n lam x 1 + bSecondKind n lam (x - 1) 1)
  ∧
  (∀ (lam x : ℝ), lam ≠ 0 → ∀ n r : ℕ, 0 < r →
    (∑ m ∈ Finset.range (n + 1), bSecondKind m lam x r * stirlingSecondR n m)
    =
    (∑ m ∈ Finset.range (n + 1), (Nat.choose n m : ℝ) * bStarOrd (n - m) (2 * x / lam - (r : ℝ)) * lam ^ (n - m) * (stirlingSecondR (m + r) r / (Nat.choose (m + r) r : ℝ)) * (2 : ℝ) ^ ((m : ℤ) + (r : ℤ) - (n : ℤ))))

end Audit.A2527s1
