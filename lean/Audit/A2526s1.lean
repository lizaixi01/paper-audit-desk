import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2526s1

def stir2 : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => stir2 n k + (k + 1) * stir2 n (k + 1)

def stir1 : ℕ → ℕ → ℤ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => stir1 n k - (n : ℤ) * stir1 n (k + 1)

noncomputable def daeheeHat (lam : ℝ) (k : ℤ) (n : ℕ) : ℝ :=
  (1 / ((n : ℝ) + 1)) * ∑ m ∈ Finset.Icc 1 (n + 1), lam ^ (m - 1) / (m : ℝ) ^ (k - 1) * (stir1 (n + 1) m : ℝ)

def claim_1 : Prop :=
  ∀ (lam : ℝ) (k : ℤ) (n : ℕ),
    lam ^ n / ((n : ℝ) + 1) ^ k =
      (1 / ((n : ℝ) + 1)) * ∑ m ∈ Finset.Icc 1 n, (m : ℝ) * daeheeHat lam k (m - 1) * (stir2 (n + 1) m : ℝ) ∧
    lam ^ n / ((n : ℝ) + 1) ^ k =
      (1 / ((n : ℝ) + 1)) * ∑ m ∈ Finset.range n, ((m : ℝ) + 1) * daeheeHat lam k m * (stir2 (n + 1) (m + 1) : ℝ)

end Audit.A2526s1
