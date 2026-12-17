import Mathlib
import Audit.A2394

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6181

open Audit.A2394

theorem prove_claim_1 : claim_1 := by
  intro x n s t hn hs hst hsum
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Matrix.det_fin_three,
    Matrix.submatrix_apply]
  unfold pencil printedPolynomial
  norm_num [Fin.succAbove, Fin.castSucc, Fin.succ, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_succ] <;> ring

end Sub.S6181
