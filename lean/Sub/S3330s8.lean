import Mathlib
import Audit.A3330
import Audit.A3330s8

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3330s8

open scoped BigOperators

theorem solution : Audit.A3330.claim_8 ↔ Audit.A3330s8.claim_1 := by
  unfold Audit.A3330.claim_8 Audit.A3330s8.claim_1
  have eq (k : ℕ) (q : ℝ) :
      (∑ j ∈ Finset.range (k+1), (j:ℝ)*((k.choose j : ℝ)*q^j*(1-q)^(k-j))) =
      ∑ j ∈ Finset.range (k+1), (k.choose j : ℝ)*q^j*(1-q)^(k-j)*(j:ℝ) := by
    apply Finset.sum_congr rfl
    intro j hj
    ring
  constructor
  · intro h k q
    rw [eq]; exact h k q
  · intro h k q
    rw [← eq]; exact h k q

end Sub.S3330s8
