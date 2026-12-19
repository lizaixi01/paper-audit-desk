import Mathlib
import Audit.A2787
import Audit.A2787s16

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2787s16

set_option maxHeartbeats 100000 in
theorem den_eq (n : ℕ) : Audit.A2787.den 7 [5] n = Audit.A2787s16.denumerant75 n := by
  unfold Audit.A2787s16.denumerant75
  simp only [Audit.A2787.den]

set_option maxHeartbeats 100000 in
theorem weight_eq (z : ℂ) (p : ℕ) : Audit.A2787.weight 7 [5] p z = Audit.A2787s16.weightedSylvester75 z p := by
  unfold Audit.A2787.weight Audit.A2787.gaps Audit.A2787s16.weightedSylvester75
  apply congrArg (fun f : ℕ → ℂ => ∑ᶠ n, f n)
  funext n
  change (if Audit.A2787.den 7 [5] n ≤ p then (n : ℂ) * z ^ n else 0) = _
  rw [den_eq]
  by_cases h : Audit.A2787s16.denumerant75 n ≤ p
  · rw [if_pos h, if_pos h]
    exact mul_comm _ _
  · rw [if_neg h, if_neg h]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A2787.claim_16 ↔ Audit.A2787s16.claim_1 := by
  unfold Audit.A2787.claim_16 Audit.A2787s16.claim_1
  simp only [weight_eq]

end Sub.S2787s16
