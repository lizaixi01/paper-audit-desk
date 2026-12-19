import Mathlib
import Audit.A1754

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8092

open Audit.A1754 Matrix Polynomial
open scoped Matrix Polynomial
variable {n : ℕ}

-- Multiplying by a block triangular matrix clears the bottom-left
-- block over the polynomial ring itself. Its determinant is X^n.
abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℝ[X]

theorem blocks (U V : M n) :
    let D := Matrix.scalar (Fin n) (X : ℝ[X])
    det (fromBlocks D (-U) (-V) D) = det (D*D-V*U) := by
  intro D
  have central : D * V = V * D := Matrix.scalar_comm X commute_X V
  have pos : D.det ≠ 0 := by
    change det (Matrix.scalar (Fin n) (X : ℝ[X])) ≠ 0
    rw [Matrix.scalar_apply,det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr (fun _ _ => X_ne_zero)
  let P := fromBlocks (1 : M n) 0 V D
  have eq : P * fromBlocks D (-U) (-V) D = fromBlocks D (-U) 0 (D*D-V*U) := by
    unfold P
    rw [fromBlocks_multiply]
    simp [central,sub_eq_neg_add]
  have d := congrArg det eq
  rw [det_mul,det_fromBlocks_zero₂₁] at d
  unfold P at d
  rw [det_fromBlocks_zero₁₂,det_one,one_mul] at d
  exact mul_left_cancel₀ pos d

theorem prove_claim_1 : Audit.A1754.claim_1 := by
  intro n A
  rw [symmetricOffDiagonal,charpoly,charpoly,charmatrix_fromBlocks,charmatrix_zero,
    ←Polynomial.coe_compRingHom_apply,RingHom.map_det]
  let D := Matrix.scalar (Fin n) (X : ℝ[X])
  have eq : (compRingHom (X^2)).mapMatrix ((A.transpose*A).charmatrix) =
      D*D-(A.transpose.map C)*(A.map C) := by
    unfold D
    rw [←map_mul,←Matrix.map_mul]
    ext i j : 2
    by_cases e : i=j
    · subst j;simp [Matrix.charmatrix,-Matrix.map_mul,pow_two]
    · simp [Matrix.charmatrix,-Matrix.map_mul,e]
  rw [eq]
  exact blocks _ _

end Sub.S8092
