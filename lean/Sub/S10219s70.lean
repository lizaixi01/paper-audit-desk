import Mathlib
import Audit.A10219
import Audit.A10219s70

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10219s70

open Audit.A10219 Audit.A10219s70 Matrix

private theorem dimBound {n r : ℕ} (U : RMat n r) (h : frame U) : r ≤ n := by
  have hr := (Matrix.rank_mul_le_left Uᵀ U).trans (Matrix.rank_le_width Uᵀ)
  unfold frame at h
  rwa [h, Matrix.rank_one, Fintype.card_fin] at hr

private theorem ortho {n r : ℕ} (X : RMat n r) :
    orthonormalColumns n r (fun i j => X i j) ↔ frame X := by
  unfold orthonormalColumns frame
  rw [← Matrix.ext_iff]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]

private theorem bound {n r : ℕ} (hn : 0 < n) (hr : 0 < r) (X : RMat n r) (μ : ℝ) :
    coherenceBound n r (fun i j => X i j) μ ↔ ∀ i, rowE X i ≤ μ * r / n := by
  unfold coherenceBound rowE
  simp only [sq_abs]
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  have hq : 0 < (r : ℝ) := by exact_mod_cast hr
  apply forall_congr'
  intro i
  rw [div_mul_eq_mul_div, div_le_iff₀ hq, le_div_iff₀ hp, mul_comm (n : ℝ)]

theorem solution : Audit.A10219.claim_70 ↔ Audit.A10219s70.claim_1 := by
  constructor
  · intro h n m r μ u v hn hm hr hμ hu hv bu bv
    have fu := (ortho (Matrix.of u)).mp hu
    have fv := (ortho (Matrix.of v)).mp hv
    exact h n m r (Matrix.of u) (Matrix.of v) μ hr (dimBound _ fu) (dimBound _ fv)
      fu fv hμ ⟨(bound hn hr (Matrix.of u) μ).mp bu,(bound hm hr (Matrix.of v) μ).mp bv⟩
  · intro h n m r U V μ hr hnr hmr fu fv hμ h0
    have hn := hr.trans_le hnr
    have hm := hr.trans_le hmr
    exact h n m r μ (fun i j => U i j) (fun i j => V i j) hn hm hr hμ
      ((ortho U).mpr fu) ((ortho V).mpr fv)
      ((bound hn hr U μ).mpr h0.1) ((bound hm hr V μ).mpr h0.2)

end Sub.S10219s70
