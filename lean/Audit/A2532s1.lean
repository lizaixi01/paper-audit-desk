import Mathlib

set_option autoImplicit false

namespace Audit.A2532s1

def paperS1 : ℕ → ℕ → ℤ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => paperS1 n k - (n : ℤ) * paperS1 n (k + 1)

def paperS2 : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => paperS2 n k + (k + 1) * paperS2 n (k + 1)

noncomputable def paperS2R (n m : ℕ) : ℝ :=
  (paperS2 n m : ℝ)

noncomputable def paperDhat (n : ℕ) (lam : ℝ) (k : ℕ) : ℝ :=
  (Finset.sum (Finset.Icc 1 (n + 1)) fun j : ℕ => (lam ^ (j - 1) / (j : ℝ) ^ (k - 1)) * (paperS1 (n + 1) j : ℝ)) / ((n : ℝ) + 1)

def claim_1 : Prop :=
  ∀ (n : ℕ) (lam : ℝ) (k : ℕ), 1 ≤ k →
    lam ^ n / ((n : ℝ) + 1) ^ k =
      (1 / ((n : ℝ) + 1)) * Finset.sum (Finset.Icc 1 n) (fun m : ℕ => (m : ℝ) * paperDhat (m - 1) lam k * paperS2R (n + 1) m) ∧
    lam ^ n / ((n : ℝ) + 1) ^ k =
      (1 / ((n : ℝ) + 1)) * Finset.sum (Finset.range n) (fun m : ℕ => ((m : ℝ) + 1) * paperDhat m lam k * paperS2R (n + 1) (m + 1))

end Audit.A2532s1
