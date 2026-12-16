import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3672s1

noncomputable def singValList {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) : List ℝ :=
  let h : Matrix.IsHermitian (A * (Matrix.conjTranspose A)) :=
    Matrix.isHermitian_mul_conjTranspose_self A
  (Finset.univ.val.map h.eigenvalues).sort (fun x y : ℝ => y ≤ x)

noncomputable def singVal {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (i : Fin m) : ℝ :=
  Real.sqrt ((singValList A).getD i.1 0)

def claim_1 : Prop :=
  ∀ (m n : ℕ), 2 ≤ m → 2 ≤ n → ∀ A : Matrix (Fin m) (Fin n) ℂ,
    ((∑ i : Fin m, (singVal A i) ^ 2 : ℝ) : ℂ) =
      (A * (Matrix.conjTranspose A)).trace

end Audit.A3672s1
