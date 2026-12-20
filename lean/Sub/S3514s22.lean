import Mathlib
import Audit.A3514
import Audit.A3514s22

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3514s22

open scoped BigOperators

theorem solution : Audit.A3514.claim_22 ↔ Audit.A3514s22.claim_1 := by
  unfold Audit.A3514.claim_22 Audit.A3514s22.claim_1
  constructor
  · intro h m α
    have e : (∑ k ∈ Finset.range (m+1), α^k*(1-α)^(m-k)*(m.choose k : ℝ)) =
        ∑ k ∈ Finset.range (m+1), (m.choose k : ℝ)*α^k*(1-α)^(m-k) := by
      apply Finset.sum_congr rfl
      intro k hk
      ring
    rw [e]
    exact h m α
  · intro h m α
    have e : (∑ k ∈ Finset.range (m+1), α^k*(1-α)^(m-k)*(m.choose k : ℝ)) =
        ∑ k ∈ Finset.range (m+1), (m.choose k : ℝ)*α^k*(1-α)^(m-k) := by
      apply Finset.sum_congr rfl
      intro k hk
      ring
    rw [← e]
    exact h m α

end Sub.S3514s22
