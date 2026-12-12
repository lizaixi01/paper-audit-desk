import Mathlib

set_option autoImplicit false

namespace Audit.A2532s6

noncomputable def fallPoly : ℕ → Polynomial ℤ
  | 0 => 1
  | n + 1 => fallPoly n * (Polynomial.X - Polynomial.C (n : ℤ))

noncomputable def S1 (n m : ℕ) : ℤ := (fallPoly n).coeff m

noncomputable def logPoly (N : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.Icc 1 N, Polynomial.C ((-1 : ℝ) ^ (j + 1) / (j : ℝ)) * Polynomial.X ^ j

noncomputable def logCoeff (m t : ℕ) : ℝ := ((logPoly t) ^ m).coeff t

noncomputable def Dhat (n : ℕ) (lam : ℝ) (k : ℕ) : ℝ :=
  (n.factorial : ℝ) * ∑ m ∈ Finset.Icc 1 (n + 1),
    lam ^ (m - 1) / ((m - 1).factorial : ℝ) / (m : ℝ) ^ k * logCoeff m (n + 1)

def claim_1 : Prop :=
  ∀ (n : ℕ) (lam : ℝ) (k : ℕ), 0 < k →
    Dhat n lam k =
      1 / ((n : ℝ) + 1) * ∑ m ∈ Finset.Icc 1 (n + 1),
        lam ^ (m - 1) / (m : ℝ) ^ (k - 1) * (S1 (n + 1) m : ℝ)

end Audit.A2532s6
