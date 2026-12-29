import Mathlib
import Audit.A3345
import Audit.A3345s8

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3345s8

open Audit.A3345s8

theorem solution : Audit.A3345.claim_8 ↔ Audit.A3345s8.claim_1 := by
  constructor
  · intro h
    unfold Audit.A3345s8.claim_1 leftSeries rightSeries
    apply PowerSeries.ext
    intro n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    by_cases e : n = 0
    · simp [leftCoeff,rightCoeff,e]
    · rw [rightCoeff,if_neg e]
      exact h n (Nat.pos_of_ne_zero e)
  · intro h n hn
    unfold Audit.A3345s8.claim_1 leftSeries rightSeries at h
    have w := congrArg (PowerSeries.coeff (R := ℤ) n) h
    rw [PowerSeries.coeff_mk,PowerSeries.coeff_mk,rightCoeff,if_neg hn.ne'] at w
    exact w

end Sub.S3345s8
