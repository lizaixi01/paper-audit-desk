import Mathlib
import Audit.A1984
import Audit.A1984s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S1984s1

theorem solution : Audit.A1984.claim_1 ↔ Audit.A1984s1.claim_1 := by
  constructor
  · intro hA n hn
    have ha : (2236 : ℝ) / 1000 < Real.sqrt 5 := by
      have hp : (0 : ℝ) < Real.sqrt 5 :=
        Real.sqrt_pos.2 (by norm_num)
      have hsq : Real.sqrt 5 ^ 2 = (5 : ℝ) := by
        simpa using (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5))
      have hx : ((2236 : ℝ) / 1000) ^ 2 < 5 := by norm_num
      nlinarith
    have hb : (3162 : ℝ) / 1000 < Real.sqrt 10 := by
      have hp : (0 : ℝ) < Real.sqrt 10 :=
        Real.sqrt_pos.2 (by norm_num)
      have hsq : Real.sqrt 10 ^ 2 = (10 : ℝ) := by
        simpa using (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10))
      have hx : ((3162 : ℝ) / 1000) ^ 2 < 10 := by norm_num
      nlinarith
    have hc : Real.sqrt 2 < (1415 : ℝ) / 1000 := by
      have hp : (0 : ℝ) < Real.sqrt 2 :=
        Real.sqrt_pos.2 (by norm_num)
      have hsq : Real.sqrt 2 ^ 2 = (2 : ℝ) := by
        simpa using (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2))
      have hx : (2 : ℝ) < ((1415 : ℝ) / 1000) ^ 2 := by norm_num
      nlinarith
    change
      |3 + 3 * Real.sqrt 5 + 7 * Real.sqrt 10 - 9 * Real.sqrt 2
        - (16116 : ℝ) / 1000| ≤ 1 / 2000 at hA
    rw [abs_le] at hA
    nlinarith [ha, hb, hc]
  · intro hB
    have h9 := hB 9 (by norm_num)
    norm_num [Audit.A1984s1.gamma25_SO_red] at h9
    have hr : Audit.A1984.reducedConstant = (16116 : ℝ) / 1000 := by
      unfold Audit.A1984.reducedConstant
      nlinarith [h9]
    change
      |Audit.A1984.reducedConstant - (16116 : ℝ) / 1000| ≤ 1 / 2000
    rw [hr]
    norm_num

end Sub.S1984s1
