import Mathlib

set_option autoImplicit false

namespace Audit.A1726s1

def Snum (i m : ℕ) : ℚ :=
  ((Nat.factorial m : ℚ)⁻¹) * ∑ l ∈ Finset.range (m + 1), (-1 : ℚ) ^ (m - l) * (Nat.choose m l : ℚ) * (l : ℚ) ^ i

def Mmat (j k i : ℕ) : Matrix (Fin j) (Fin j) ℚ :=
  Matrix.of (fun r c => if c.val = 0 then ((Nat.factorial (i + r.val - 1) : ℚ)⁻¹) * (Nat.choose k (i + r.val) : ℚ) else if r.val ≤ c.val then Snum (i + c.val) (i + r.val) else 0)

def Mdet (j k i : ℕ) : ℚ :=
  (Mmat j k i).det

def acoef (k i : ℕ) : ℚ :=
  (-1 : ℚ) ^ (i ^ 2 + 1) * Mdet (k - i + 1) k i

def bcoef (k i : ℕ) : ℚ :=
  (-1 : ℚ) ^ (i - 1) * acoef k i

def claim_1 : Prop :=
  ∀ (i k : ℕ) (t : ℝ), 1 ≤ i → i ≤ k → t ≠ 0 →
    (1 / (Real.exp t - 1) ^ k : ℝ) =
      1 + ∑ i' ∈ Finset.Icc 1 k, (bcoef k i' : ℝ) * iteratedDeriv (i' - 1) (fun x : ℝ => 1 / (1 - Real.exp (-x))) t

end Audit.A1726s1
