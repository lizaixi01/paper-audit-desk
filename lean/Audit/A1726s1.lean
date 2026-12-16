import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A1726s1

noncomputable def Sval (n m : ℕ) : ℝ :=
  ((Nat.factorial m : ℝ))⁻¹ * ∑ ℓ ∈ Finset.range (m + 1), (-1 : ℝ) ^ (m - ℓ) * (Nat.choose m ℓ : ℝ) * (ℓ : ℝ) ^ n

noncomputable def Ment (k i r c : ℕ) : ℝ :=
  if c = 0 then ((Nat.factorial (i + r - 1) : ℝ))⁻¹ * (Nat.choose k (i + r) : ℝ)
  else if i + r > i + c then 0
  else Sval (i + c) (i + r)

noncomputable def Mmat (j k i : ℕ) : Matrix (Fin j) (Fin j) ℝ :=
  fun r c => Ment k i r.val c.val

noncomputable def Mdet (j k i : ℕ) : ℝ :=
  Matrix.det (Mmat j k i)

noncomputable def aCoeff (k i : ℕ) : ℝ :=
  (-1 : ℝ) ^ (i ^ 2 + 1) * Mdet (k - i + 1) k i

noncomputable def bCoeff (k i : ℕ) : ℝ :=
  (-1 : ℝ) ^ (i - 1) * aCoeff k i

noncomputable def gFunc (t : ℝ) : ℝ :=
  1 / (1 - Real.exp (-t))

def claim_1 : Prop :=
  ∀ i k : ℕ, 1 ≤ i → i ≤ k → ∀ t : ℝ, t ≠ 0 →
    1 / (Real.exp t - 1) ^ k =
      1 + ∑ i' ∈ Finset.Icc 1 k, bCoeff k i' * iteratedDeriv (i' - 1) gFunc t

end Audit.A1726s1
