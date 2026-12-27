import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9432s1

open Matrix
abbrev RealMat (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ

noncomputable def gramCost {m n d : ℕ} (P : RealMat m d) (Q : RealMat n d) : ℝ :=
  ((∑ i, ∑ j, (P i j)^2) + (∑ i, ∑ j, (Q i j)^2)) / 2

def claim_1 : Prop :=
  ∀ (m n p : ℕ) (A : RealMat m n →ₗ[ℝ] (Fin p → ℝ))
    (X₀ : RealMat m n) (r : ℕ), X₀.rank ≤ r →
    ∃ (L : RealMat m r) (R : RealMat n r),
      A (L * R.transpose) = A X₀ ∧
      ∀ (d : ℕ) (P : RealMat m d) (Q : RealMat n d),
        A (P * Q.transpose) = A X₀ → gramCost L R ≤ gramCost P Q

end Audit.A9432s1
