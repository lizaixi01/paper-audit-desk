import Mathlib
import Audit.A3006
import Audit.A3006s11

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3006s11

theorem solution : Audit.A3006.claim_11 ↔ Audit.A3006s11.claim_1 := by
  have conv (n : ℕ) :
      (((n : ℚ) - 1) ^ 2 / 4 + 1 < ((n ^ 2 / 4 : ℕ) : ℚ)) ↔
        ((n : ℝ) - 1) ^ 2 / 4 + 1 < (Audit.A3006.fl4 n : ℝ) := by
    rw [← Rat.cast_lt (K := ℝ)]
    push_cast
    simp only [Audit.A3006.fl4, pow_two]
  constructor
  · intro h k n hk hn
    exact (conv n).mpr (h k n (by omega) hn)
  · intro h k n hk hn
    exact (conv n).mp (h k n (by omega) hn)

end Sub.S3006s11
