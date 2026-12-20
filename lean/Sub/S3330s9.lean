import Mathlib
import Audit.A3330
import Audit.A3330s9

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3330s9

open scoped BigOperators

theorem solution : Audit.A3330.claim_9 ↔ Audit.A3330s9.claim_1 := by
  unfold Audit.A3330.claim_9 Audit.A3330s9.claim_1
  have eq (k : ℕ) (q : ℝ) :
      (∑ j ∈ Finset.range (k+1), q^j*(1-q)^(k-j)*(k.choose j : ℝ)) =
      ∑ j ∈ Finset.range (k+1), (k.choose j : ℝ)*q^j*(1-q)^(k-j) := by
    apply Finset.sum_congr rfl
    intro j hj
    ring
  constructor
  · intro h k q
    rw [eq]; exact h k q
  · intro h k q
    rw [← eq]; exact h k q

end Sub.S3330s9
