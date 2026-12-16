import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3672s13

noncomputable def normOne {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, |A i j|

noncomputable def trAAstar {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin m, (A * A.conjTranspose) i i

noncomputable def energy {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  if h : (A * A.conjTranspose).IsHermitian then
    ∑ i : Fin m, Real.sqrt (h.eigenvalues i)
  else 0

noncomputable def boundValue (m n : ℕ) (α x : ℝ) : ℝ :=
  x / Real.sqrt ((m : ℝ) * (n : ℝ)) +
    Real.sqrt (((m : ℝ) - 1) *
      (α * x - x ^ 2 / ((m : ℝ) * (n : ℝ))))

noncomputable def maximizingNorm (m n : ℕ) (α : ℝ) : ℝ :=
  ((m : ℝ) + Real.sqrt (m : ℝ)) * α * (n : ℝ) / 2

def claim_1 : Prop :=
  ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (α : ℝ),
    0 < m → m ≤ n →
    (∀ i j, 0 ≤ A i j) →
    (∀ i j, A i j ≤ α) →
    (∃ i j, A i j = α) →
    (n : ℝ) * α ≤ normOne A →
    trAAstar A ≤ α * normOne A →
    energy A ≤ boundValue m n α (normOne A) ∧
    (∀ x : ℝ,
      (n : ℝ) * α ≤ x →
      x ≤ (m : ℝ) * (n : ℝ) * α →
      boundValue m n α x ≤ boundValue m n α (maximizingNorm m n α))

end Audit.A3672s13
