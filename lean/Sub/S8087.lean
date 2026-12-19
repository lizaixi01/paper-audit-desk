import Mathlib
import Audit.A1738

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8087

open Audit.A1738 Finset Matrix

-- With L = D - A, substituting t = -lambda - 1 yields
-- A + t D = -D^(1/2) (normalizedLaplacian + lambda I) D^(1/2).
theorem correctDet {n : ℕ} (adj : Fin n → Fin n → Bool) (t : ℝ)
    (diag : ∀ i, adj i i = false) (positive : ∀ i, 0 < lapDegree adj i) :
    (adjacencyMatrix adj + (-t-1) • degreeMatrix adj).det =
      (-1:ℝ)^n * (∏ i, (lapDegree adj i:ℝ)) *
        (normalizedLaplacian adj+t • 1).det := by
  let D := fun i => Real.sqrt (lapDegree adj i)
  let B := normalizedLaplacian adj+t • 1
  have eq : adjacencyMatrix adj + (-t-1) • degreeMatrix adj =
      -(diagonal D * B * diagonal D) := by
    ext i j
    rw [Matrix.add_apply,Matrix.smul_apply,degreeMatrix,diagonal_apply,
      Matrix.neg_apply,mul_diagonal,diagonal_mul]
    by_cases same : i=j
    · subst j
      have h : D i*D i=(lapDegree adj i:ℝ) := Real.mul_self_sqrt (by positivity)
      simp [B,adjacencyMatrix,normalizedLaplacian,diag]
      linear_combination (1+t)*h
    · have a : 0 < D i := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (positive i))
      have b : 0 < D j := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (positive j))
      simp [B,normalizedLaplacian,same]
      unfold D at *
      field_simp
  have sq : (∏ i, D i)*(∏ i, D i)=(∏ i, (lapDegree adj i:ℝ)) := by
    rw [←prod_mul_distrib]
    exact prod_congr rfl (fun i _ => Real.mul_self_sqrt (by positivity))
  rw [eq,det_neg,det_mul,det_mul,det_diagonal,Fintype.card_fin,←sq]
  unfold B
  ring

-- The single-edge graph has no isolated vertices. At lambda = 1 the
-- left determinant is 3, whereas the displayed right side is -1.
theorem refute_claim_1 : ¬ Audit.A1738.claim_1 := by
  intro h
  let adj := fun i j : Fin 2 => decide (i≠j)
  have degree (i : Fin 2) : lapDegree adj i = 1 := by fin_cases i <;> decide
  have eq := h 2 adj 1 (fun i => by simp [adj])
    (fun i j => by simp [adj];exact eq_comm) (fun i => by rw [degree];decide)
  norm_num [Matrix.det_fin_two,Fin.prod_univ_two,Matrix.add_apply,Matrix.sub_apply,
    Matrix.smul_apply,degreeMatrix,Matrix.diagonal_apply,normalizedLaplacian,
    adjacencyMatrix,Matrix.one_apply,degree] at eq
  norm_num [adj] at eq

end Sub.S8087
