import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3672s14

noncomputable def paperNormOne {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) : ℝ :=
  ∑ i, ∑ j, (A i j).re

noncomputable def paperTraceAA {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) : ℝ :=
  (Matrix.trace (A * A.conjTranspose)).re

noncomputable def paperSingularValues {r : ℕ} (B : Matrix (Fin r) (Fin r) ℂ)
    (hB : B.IsHermitian) : Fin r → ℝ :=
  fun i => Real.sqrt (hB.eigenvalues i)

noncomputable def paperEnergy {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) : ℝ :=
  ∑ i, paperSingularValues (A * A.conjTranspose) (by
    change (A * A.conjTranspose).conjTranspose = A * A.conjTranspose
    simp) i

def claim_1 : Prop :=
  ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℂ) (α : ℝ),
    2 ≤ m →
    m ≤ n →
    (∀ i j, (A i j).im = 0 ∧ 0 ≤ (A i j).re) →
    (∃ i j, (A i j).re = α) →
    (∀ i j, (A i j).re ≤ α) →
    (n : ℝ) * α ≤ paperNormOne A →
    paperEnergy A ≤
      paperNormOne A / Real.sqrt ((m : ℝ) * (n : ℝ)) +
        Real.sqrt ((m : ℝ) - 1) *
          (paperTraceAA A - (paperNormOne A) ^ 2 / ((m : ℝ) * (n : ℝ))) ∧
    paperEnergy A ≤
      α * Real.sqrt (n : ℝ) * ((m : ℝ) + Real.sqrt (m : ℝ)) / 2

end Audit.A3672s14
