import Mathlib
import Audit.A3244
import Audit.A3244s41

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3244s41

set_option maxHeartbeats 100000 in
theorem signedSum (N r : ℕ) :
    (∑ k ∈ Finset.range (N/3+1), (Nat.choose N (3*k+r) : ℤ) * -((-1 : ℤ)^k)) =
    -Audit.A3244.stepsL 3 r N := by
  unfold Audit.A3244.stepsL
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  rw [mul_neg]

set_option maxHeartbeats 100000 in
theorem weightedSum (N r : ℕ) :
    (∑ k ∈ Finset.range (N/3+1), (Nat.choose N (3*k+r) : ℤ) * -((-1 : ℤ)^k) * 8) =
    -8 * Audit.A3244.stepsL 3 r N := by
  rw [← Finset.sum_mul, signedSum, neg_mul, neg_mul, mul_comm (Audit.A3244.stepsL 3 r N) 8]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3244.claim_41 ↔ Audit.A3244s41.claim_1 := by
  unfold Audit.A3244.claim_41 Audit.A3244s41.claim_1
  constructor
  · intro h q
    rw [weightedSum, weightedSum]
    exact h q
  · intro h q
    rw [← weightedSum, ← weightedSum]
    exact h q

end Sub.S3244s41
