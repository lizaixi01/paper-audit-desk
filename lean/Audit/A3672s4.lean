import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3672s4

noncomputable def singularValues {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) : Fin m → ℝ :=
  fun i => Real.sqrt ((Matrix.isHermitian_mul_conjTranspose_self A).eigenvalues i)

def claim_1 : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian),
    ∃ e : Equiv.Perm (Fin n),
      Antitone (fun i => |hA.eigenvalues (e i)|) ∧
      ∀ i, singularValues A i = |hA.eigenvalues (e i)|

end Audit.A3672s4
