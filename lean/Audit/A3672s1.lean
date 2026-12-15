import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3672s1

noncomputable def paperSingularValues {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    Fin (min m n) → ℝ :=
  fun i => Real.sqrt ((Matrix.IsHermitian.eigenvalues
    (Matrix.isHermitian_conjTranspose_mul_self A)) ⟨i.val, by
      have h1 : i.val < min m n := i.isLt
      have h2 : min m n ≤ n := Nat.min_le_right m n
      omega⟩)

noncomputable def paperSigma {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (i : ℕ) : ℝ :=
  if h : i < min m n then paperSingularValues A ⟨i, h⟩ else 0

def claim_1 : Prop :=
  ∀ (m n : ℕ), 2 ≤ m → 2 ≤ n →
    ∀ (A : Matrix (Fin m) (Fin n) ℂ),
      ((∑ i ∈ Finset.range m, (paperSigma A i) ^ 2 : ℝ) : ℂ) =
        Matrix.trace (A * A.conjTranspose)

end Audit.A3672s1
