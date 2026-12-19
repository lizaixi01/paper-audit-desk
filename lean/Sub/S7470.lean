import Mathlib
import Audit.A6764

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7470

theorem prove_claim_3 : Audit.A6764.claim_3 := by
  intro l r _ _
  have h : Audit.A6764.qInvLR (-l) (-r) = Audit.A6764.qInvLR l r := by
    apply LinearMap.ext
    intro x
    simp only [Audit.A6764.qInvLR, Audit.A6764.qLeftMul, Audit.A6764.qRightMul,
      LinearMap.coe_comp, Function.comp_apply, LinearMap.mul_apply', LinearMap.flip_apply,
      neg_neg, mul_neg, neg_mul]
  unfold Audit.A6764.qPlaneOf
  rw [h]

theorem refute_claim_2 : ¬ Audit.A6764.claim_2 := by
  intro h
  have hsymm : Matrix.transpose (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 0; 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hidem : (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) * !![1, 0; 0, 0] = !![1, 0; 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have htrace : Matrix.trace (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) = ((1 : ℕ) : ℝ) := by
    simp [Matrix.trace, Fin.sum_univ_two]
  have hmain := h 2 1 (by norm_num) (by norm_num) (by norm_num)
    !![1, 0; 0, 0] !![1, 0; 0, 0] hsymm hidem htrace hsymm hidem htrace
  have hrad := hmain.2.2.2.2.1
  have hval : Audit.A6764.frobSq (Audit.A6764.detraced 2 1 (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ)) = 1 / 2 := by
    simp [Audit.A6764.detraced, Audit.A6764.frobSq, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]
    norm_num
  rw [hval] at hrad
  have hrad' : Real.sqrt (1 / 2) = 1 := by
    rw [hrad]
    have h1 : ((1 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) / ((1 : ℕ) : ℝ) = 1 := by norm_num
    rw [h1, Real.sqrt_one]
  have hsq : (1 : ℝ) / 2 = 1 := by
    calc (1 : ℝ) / 2 = (Real.sqrt (1 / 2)) ^ 2 := by rw [Real.sq_sqrt] <;> norm_num
      _ = (1 : ℝ) ^ 2 := by rw [hrad']
      _ = 1 := by norm_num
  norm_num at hsq

end Sub.S7470
