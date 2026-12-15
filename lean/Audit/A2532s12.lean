import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2532s12

def S1 : ℕ → ℕ → ℤ
  | 0, k => if k = 0 then 1 else 0
  | n + 1, 0 => 0
  | n + 1, k + 1 => S1 n k - (n : ℤ) * S1 n (k + 1)

noncomputable def Dlam (n : ℕ) (lam : ℝ) : ℝ :=
  ((n : ℝ) + 1)⁻¹ * ∑ m ∈ Finset.Icc 1 (n + 1), lam ^ (m - 1) * (S1 (n + 1) m : ℝ)

noncomputable def multiCoeff {r : ℕ} (n : ℕ) (l : Fin r → ℕ) : ℝ :=
  (n.factorial : ℝ) / ∏ i, ((l i).factorial : ℝ)

noncomputable def misDenom {r : ℕ} (l : Fin r → ℕ) : ℝ :=
  ∏ i, (if i.val + 1 = r then (1 : ℝ) + 1 else (l i : ℝ) + 1)

noncomputable def DlamOrd (r n : ℕ) (lam : ℝ) : ℝ :=
  ∑ l ∈ Finset.univ.filter (fun l : Fin r → Fin (n + 1) => ∑ i, (l i).val = n),
    multiCoeff n (fun i => (l i).val) * ∏ i, Dlam ((l i).val) lam

def claim_1 : Prop :=
  ∀ (n m r : ℕ) (lam : ℝ),
    DlamOrd r n lam =
      (∑ l ∈ Finset.univ.filter (fun l : Fin r → Fin (m + 1) => ∑ i, (l i).val = m),
        multiCoeff n (fun i => (l i).val) * ∏ i, Dlam ((l i).val) lam) ∧
    (∑ l ∈ Finset.univ.filter (fun l : Fin r → Fin (m + 1) => ∑ i, (l i).val = m),
        multiCoeff n (fun i => (l i).val) * ∏ i, Dlam ((l i).val) lam) =
      ∑ m ∈ Finset.range (n + 1), lam ^ m *
        ∑ l ∈ Finset.univ.filter (fun l : Fin r → Fin (m + 1) => ∑ i, (l i).val = m),
          multiCoeff m (fun i => (l i).val) *
            ((S1 (n + r) (m + r) : ℝ) / misDenom (fun i => (l i).val)) *
            (((m + r).choose r : ℝ) / ((n + r).choose r : ℝ))

end Audit.A2532s12
