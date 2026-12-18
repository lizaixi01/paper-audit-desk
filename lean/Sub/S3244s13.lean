import Mathlib
import Audit.A3244
import Audit.A3244s13

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3244s13

set_option maxHeartbeats 100000 in
theorem sameW (n : ℕ) : Audit.A3244.W n = Audit.A3244s13.W n := by
  have he : Audit.A3244.denL 3 Audit.A3244.unrestrictedL =
      PowerSeries.mk (fun k : ℕ => (1 : ℚ) / (Nat.factorial (3 * k) : ℚ)) := by
    ext k
    rw [Audit.A3244.denL, PowerSeries.coeff_mk, PowerSeries.coeff_mk, Audit.A3244.acceptL, Audit.A3244.unrestrictedL, if_pos (Or.inr rfl)]
    rfl
  unfold Audit.A3244.W Audit.A3244.fullL Audit.A3244s13.W
  by_cases hn : 3 ∣ n
  · rw [if_pos hn, if_pos hn]
    unfold Audit.A3244.intL Audit.A3244.valL Audit.A3244.coeffL
    rw [he, Nat.mul_comm 3 (n / 3), Nat.div_mul_cancel hn]
  · rw [if_neg hn, if_neg hn]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3244.claim_13 ↔ Audit.A3244s13.claim_1 := by
  unfold Audit.A3244.claim_13 Audit.A3244s13.claim_1
  constructor
  · intro h n
    rw [← sameW, ← sameW, ← sameW]
    exact h n
  · intro h n
    rw [sameW, sameW, sameW]
    exact h n

end Sub.S3244s13
