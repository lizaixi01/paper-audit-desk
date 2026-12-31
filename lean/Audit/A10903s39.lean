import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10903s39

def rowDeg (n : ℕ) (E : Finset (ℕ × ℕ)) (i : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter (fun j => (i, j) ∈ E)).card

def colDeg (m : ℕ) (E : Finset (ℕ × ℕ)) (j : ℕ) : ℕ :=
  ((Finset.Icc 1 m).filter (fun i => (i, j) ∈ E)).card

noncomputable def epsOf (m n : ℕ) (E : Finset (ℕ × ℕ)) : ℝ :=
  ((E.card : ℕ) : ℝ) / Real.sqrt ((m : ℝ) * (n : ℝ))

noncomputable def setAl (m n : ℕ) (α : ℝ) (E : Finset (ℕ × ℕ)) : Finset ℕ :=
  (Finset.Icc 1 m).filter
    (fun i => (rowDeg n E i : ℝ) ≤ 2 * epsOf m n E / Real.sqrt α)

noncomputable def setAr (m n : ℕ) (α : ℝ) (E : Finset (ℕ × ℕ)) : Finset ℕ :=
  (Finset.Icc 1 n).filter
    (fun j => (colDeg m E j : ℝ) ≤ 2 * epsOf m n E * Real.sqrt α)

noncomputable def QEntry (m n : ℕ) (α : ℝ) (E : Finset (ℕ × ℕ))
    (i j : ℕ) : ℕ :=
  if (i, j) ∈ E ∧ i ∉ setAr m n α E ∧ j ∉ setAl m n α E then 1 else 0

noncomputable def qRowDeg (m n : ℕ) (α : ℝ) (E : Finset (ℕ × ℕ))
    (i : ℕ) : ℕ :=
  (Finset.Icc 1 n).sum (fun j => QEntry m n α E i j)

noncomputable def qColDeg (m n : ℕ) (α : ℝ) (E : Finset (ℕ × ℕ))
    (j : ℕ) : ℕ :=
  (Finset.Icc 1 m).sum (fun i => QEntry m n α E i j)

noncomputable def claim_1 : Prop :=
  ∀ (m n : ℕ) (α : ℝ) (E : Finset (ℕ × ℕ)),
    0 < n →
    1 ≤ α →
    (m : ℝ) = (n : ℝ) * α →
    E ⊆ (Finset.Icc 1 m).product (Finset.Icc 1 n) →
      (∀ i, i ∈ Finset.Icc 1 m →
        (qRowDeg m n α E i : ℝ) ≤
          2 * epsOf m n E / Real.sqrt α) ∧
      (∀ j, j ∈ Finset.Icc 1 n →
        (qColDeg m n α E j : ℝ) ≤
          2 * epsOf m n E * Real.sqrt α)

end Audit.A10903s39
