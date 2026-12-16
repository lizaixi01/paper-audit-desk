import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3672s12

noncomputable def entryNormOne {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i, ∑ j, A i j

noncomputable def gramTrace {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  Matrix.trace (A * A.transpose)

noncomputable def matrixEnergy {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  (((A * A.transpose).charpoly.roots).map (fun x => Real.sqrt x)).sum

noncomputable def claim_1 : Prop :=
  ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (α : ℝ),
    0 < m → m ≤ n →
    (∀ i j, 0 ≤ A i j) →
    (∃ i j, α = A i j) →
    (∀ i j, A i j ≤ α) →
    (n : ℝ) * α ≤ entryNormOne A →
    matrixEnergy A ≤
      entryNormOne A / Real.sqrt ((m : ℝ) * (n : ℝ)) +
        Real.sqrt (((m : ℝ) - 1) *
          (α * entryNormOne A -
            (entryNormOne A) ^ 2 / ((m : ℝ) * (n : ℝ))))

end Audit.A3672s12
