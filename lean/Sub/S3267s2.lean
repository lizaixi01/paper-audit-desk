import Mathlib
import Audit.A3267
import Audit.A3267s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3267s2

private lemma mulVec_mat1_iff (x : Fin 3 → ℚ) :
    Matrix.mulVec Audit.A3267s2.mat1 x = 0 ↔
      (40 * x 0 - 15 * x 2 = 0) ∧ (40 * x 0 - 15 * x 1 = 0) := by
  rw [funext_iff]
  simp only [Fin.forall_fin_two, Pi.zero_apply, Matrix.mulVec, dotProduct,
    Audit.A3267s2.mat1, Fin.sum_univ_three, Fin.isValue, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  constructor
  · rintro ⟨h0, h1⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h0, h1⟩
    exact ⟨by linarith, by linarith⟩

theorem solution : Audit.A3267.claim_2 ↔ Audit.A3267s2.claim_1 := by
  unfold Audit.A3267.claim_2 Audit.A3267s2.claim_1
  constructor
  · rintro ⟨h_null, h1, h2⟩
    refine ⟨?_, ?_, ?_, ⟨rfl, rfl, rfl⟩⟩
    · rw [mulVec_mat1_iff]
      exact (h_null ![3, 8, 8]).mpr ⟨1, by ext i; fin_cases i <;> norm_num⟩
    · intro x
      rw [mulVec_mat1_iff]
      exact h_null x
    · ext i
      fin_cases i
      · change (3 : ℚ) = 11520 * (1 / 3840)
        rw [mul_one_div, h1]
      · change (8 : ℚ) = 11520 * (1 / 1440)
        rw [mul_one_div, h2]
      · change (8 : ℚ) = 11520 * (1 / 1440)
        rw [mul_one_div, h2]
  · rintro ⟨_, h_null, h_vec, _⟩
    refine ⟨?_, ?_, ?_⟩
    · intro x
      rw [← mulVec_mat1_iff]
      exact h_null x
    · have h0 : (3 : ℚ) = 11520 * (1 / 3840) := congr_fun h_vec 0
      rw [mul_one_div] at h0
      exact h0.symm
    · have h1 : (8 : ℚ) = 11520 * (1 / 1440) := congr_fun h_vec 1
      rw [mul_one_div] at h1
      exact h1.symm

end Sub.S3267s2
