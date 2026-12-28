import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10219s35

noncomputable def nuclearNorm (n : ℕ) (X : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n,
    Real.sqrt ((Matrix.isHermitian_conjTranspose_mul_self X).eigenvalues i)

def claim_1 : Prop :=
  ∀ (n : ℕ) (X Y : Matrix (Fin n) (Fin n) ℝ) (t : ℝ),
    0 ≤ t → t ≤ 1 →
      nuclearNorm n ((1 - t) • X + t • Y) ≤
        (1 - t) * nuclearNorm n X + t * nuclearNorm n Y

end Audit.A10219s35
