import Mathlib
import Audit.A3659
import Audit.A3659s56

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3659s56

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3659.claim_56 ↔ Audit.A3659s56.claim_1 := by
  unfold Audit.A3659.claim_56 Audit.A3659s56.claim_1 Audit.A3659.srRounded2
    Audit.A3659.srNoiseConst Audit.A3659.srNoiseDenom
  dsimp only
  have hs : Real.sqrt (1 / 3 : ℝ) * Real.sqrt (1 + 1 / 5) =
      Real.sqrt ((1 + 1 / 5) / 3) := by
    have h : (0 : ℝ) ≤ 1 / 3 := div_nonneg zero_le_one zero_le_three
    rw [← Real.sqrt_mul h]
    rw [div_mul_eq_mul_div, one_mul]
  rw [hs]

end Sub.S3659s56
