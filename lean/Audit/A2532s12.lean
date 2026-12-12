import Mathlib

set_option autoImplicit false

namespace Audit.A2532s12

noncomputable def S1sig (n k : ℕ) : ℤ :=
  (((∏ i ∈ Finset.range n, (Polynomial.X - Polynomial.C (i : ℤ))) : Polynomial ℤ).coeff k)

noncomputable def Dlam (n : ℕ) (lam : ℝ) : ℝ :=
  (1 / (((n + 1 : ℕ) : ℝ))) * ∑ m ∈ Finset.Icc 1 (n + 1), lam ^ (m - 1) * (((S1sig (n + 1) m : ℤ) : ℝ))

noncomputable def multCoeff {r : ℕ} (N : ℕ) (l : Fin r → ℕ) : ℝ :=
  ((Nat.factorial N : ℕ) : ℝ) / ∏ i : Fin r, (((Nat.factorial (l i) : ℕ) : ℝ))

noncomputable def denomMisprint {r : ℕ} (l : Fin r → ℕ) : ℝ :=
  ∏ i : Fin r, (if i.val + 1 = r then (1 + 1 : ℝ) else ((l i : ℕ) : ℝ) + 1)

noncomputable def sumTuples (m r : ℕ) (f : (Fin r → ℕ) → ℝ) : ℝ :=
  ∑ l : Fin r → Fin (m + 1), if (∑ i : Fin r, (l i).val) = m then f (fun i => (l i).val) else 0

noncomputable def Dorder (n r : ℕ) (lam : ℝ) : ℝ :=
  sumTuples n r (fun l => multCoeff n l * ∏ i : Fin r, Dlam (l i) lam)

def claim_1 : Prop :=
  ∀ (n m r : ℕ) (lam : ℝ),
    Dorder n r lam =
      sumTuples m r (fun l => multCoeff n l * ∏ i : Fin r, Dlam (l i) lam) ∧
    Dorder n r lam =
      ∑ mm ∈ Finset.range (n + 1),
        lam ^ mm *
          sumTuples mm r (fun l =>
            multCoeff mm l *
              ((((S1sig (n + r) (mm + r) : ℤ) : ℝ)) / denomMisprint l) *
              (((Nat.choose (mm + r) r : ℕ) : ℝ) / ((Nat.choose (n + r) r : ℕ) : ℝ)))

end Audit.A2532s12
