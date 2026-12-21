import Audit.A2004

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9163

set_option maxRecDepth 4096 in
theorem solution {{N : ℝ}} (h : N - 1 ≤ Audit.A2004.precedingBound) : N < 10 ^ 103 := by
  have ten : Real.log 10 ≤ 6 := by
    refine le_trans (Real.log_le_log (by norm_num) (by norm_num : (10 : ℝ) ≤ 4 ^ 2)) ?_
    rw [Real.log_pow]
    norm_num
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
  have hl : Real.log (200 * 35 * 10 ^ 96) ≤ 809 := by
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow,
        Real.log_mul (by norm_num) (by norm_num)]
    norm_num
    linarith only [ten, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 200),
      Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 35)]
  unfold Audit.A2004.precedingBound at h
  have hu := mul_le_mul_of_nonneg_left hl (by norm_num : (0 : ℝ) ≤ 320 * 35 * 10 ^ 96)
  have hN : N ≤ 320 * 35 * 10 ^ 96 * 809 + 1 := sub_le_iff_le_add.mp (h.trans hu)
  exact hN.trans_lt (by norm_num)

end Sub.S9163
