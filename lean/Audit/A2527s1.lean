import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2527s1

noncomputable def logLam (lam y : ℝ) : ℝ :=
  (y ^ lam - 1) / lam

noncomputable def bCoeff (n : ℕ) (lam x : ℝ) (r : ℕ) : ℝ :=
  iteratedDeriv n (fun t : ℝ => if t = 0 then (1 + t) ^ x else (t / logLam lam (1 + t)) ^ r * (1 + t) ^ x) 0

noncomputable def bStarCoeff (n : ℕ) (lam x : ℝ) : ℝ :=
  iteratedDeriv n (fun t : ℝ => if t = 0 then 2 * (1 + t) ^ x else (((1 + t) - (1 + t)⁻¹) / logLam lam (1 + t)) * (1 + t) ^ x) 0

noncomputable def berStarCoeff (n : ℕ) (x : ℝ) : ℝ :=
  iteratedDeriv n (fun t : ℝ => if t = 0 then Real.exp (x * t) / 2 else t / (Real.exp t - Real.exp (-t)) * Real.exp (x * t)) 0

noncomputable def stirlingSecondFun (n k : ℕ) : ℝ :=
  (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ (k - j) * (Nat.choose k j : ℝ) * (j : ℝ) ^ n) / (Nat.factorial k : ℝ)

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (lam x : ℝ) (n r : ℕ), lam ≠ 0 → 0 < r →
    bStarCoeff n lam x = bCoeff n lam x 1 + bCoeff n lam (x - 1) 1 ∧
    (∑ m ∈ Finset.range (n + 1), bCoeff m lam x r * stirlingSecondFun n m) =
      (∑ m ∈ Finset.range (n + 1), (Nat.choose n m : ℝ) * berStarCoeff (n - m) (2 * x / lam - (r : ℝ)) * lam ^ (n - m) * (stirlingSecondFun (m + r) r / (Nat.choose (m + r) r : ℝ)) * (2 : ℝ) ^ ((m : ℤ) + (r : ℤ) - (n : ℤ))) ∧
    (∀ t : ℝ, -1 < t → t ≠ 0 → logLam lam (1 + t) ≠ 0 →
      (((1 + t) - (1 + t)⁻¹) / logLam lam (1 + t) * (1 + t) ^ x =
        t / logLam lam (1 + t) * (1 + t) ^ x * (1 + (1 + t)⁻¹)) ∧
      (((1 + t) - (1 + t)⁻¹) / logLam lam (1 + t) * (1 + t) ^ x =
        t / logLam lam (1 + t) * (1 + t) ^ x + t / logLam lam (1 + t) * (1 + t) ^ (x - 1)))

end Audit.A2527s1
