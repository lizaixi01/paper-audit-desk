import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3672s15

noncomputable def nrm1 {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, |A i j|

noncomputable def trAAstar {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2

noncomputable def maxEntry {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  sSup (Set.range (fun p : Fin m × Fin n => A p.1 p.2))

noncomputable def matEnergy {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  (((A * A.transpose).charpoly).roots.map Real.sqrt).sum

def claim_1 : Prop :=
  ∀ (m n : ℕ) (hm : 0 < m) (hmn : m ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (α : ℝ) (hα : α = maxEntry A)
    (h : nrm1 A < (n : ℝ) * α),
    matEnergy A ≤ Real.sqrt ((m : ℝ) * trAAstar A) ∧
    Real.sqrt ((m : ℝ) * trAAstar A) ≤ Real.sqrt ((m : ℝ) * α * nrm1 A) ∧
    Real.sqrt ((m : ℝ) * α * nrm1 A) ≤ Real.sqrt ((m : ℝ) * (n : ℝ)) * α ∧
    Real.sqrt ((m : ℝ) * (n : ℝ)) * α ≤ α * ((m : ℝ) + Real.sqrt (m : ℝ)) * Real.sqrt (n : ℝ) / 2

end Audit.A3672s15
