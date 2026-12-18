import Mathlib
import Audit.A3244
import Audit.A3244s33

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3244s33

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
theorem solution : Audit.A3244.claim_33 ↔ Audit.A3244s33.claim_1 := by
  unfold Audit.A3244.claim_33 Audit.A3244s33.claim_1
  constructor
  · intro h q
    rw [signedSum, signedSum]
    exact h q
  · intro h q
    rw [← signedSum, ← signedSum]
    exact h q

end Sub.S3244s33
