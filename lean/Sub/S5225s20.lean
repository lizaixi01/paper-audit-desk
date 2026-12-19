import Mathlib
import Audit.A5225
import Audit.A5225s20

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5225s20

set_option maxHeartbeats 100000 in
theorem sameW (n : ℕ) : Audit.A5225.W n = Audit.A5225s20.W n := by
  have he : Audit.A5225.denL 3 Audit.A5225.unrestrictedL =
      PowerSeries.mk (fun k : ℕ => (1 : ℚ) / (Nat.factorial (3 * k) : ℚ)) := by
    ext k
    rw [Audit.A5225.denL, PowerSeries.coeff_mk, PowerSeries.coeff_mk, Audit.A5225.acceptL, Audit.A5225.unrestrictedL, if_pos (Or.inr rfl)]
    rfl
  unfold Audit.A5225.W Audit.A5225.fullL Audit.A5225s20.W
  by_cases hn : 3 ∣ n
  · rw [if_pos hn, if_pos hn]
    unfold Audit.A5225.intL Audit.A5225.valL Audit.A5225.coeffL
    rw [he, Nat.mul_comm 3 (n / 3), Nat.div_mul_cancel hn]
  · rw [if_neg hn, if_neg hn]

set_option maxHeartbeats 100000 in
set_option maxHeartbeats 100000 in
theorem solution : Audit.A5225.claim_20 ↔ Audit.A5225s20.claim_1 := by
  unfold Audit.A5225.claim_20 Audit.A5225s20.claim_1
  constructor
  · intro h n hn
    rw [← sameW]
    have hsum : (∑ k ∈ Finset.range (3*n+2), ((9*n+3).choose (3*k) : ℤ) * Audit.A5225s20.W (3*k)) =
        ∑ k ∈ Finset.range (3*n+2), ((9*n+3).choose (3*k) : ℤ) * Audit.A5225.W (3*k) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [sameW]
    rw [hsum]
    exact h n hn
  · intro h n hn
    rw [sameW]
    have hsum : (∑ k ∈ Finset.range (3*n+2), ((9*n+3).choose (3*k) : ℤ) * Audit.A5225.W (3*k)) =
        ∑ k ∈ Finset.range (3*n+2), ((9*n+3).choose (3*k) : ℤ) * Audit.A5225s20.W (3*k) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [sameW]
    rw [hsum]
    exact h n hn

end Sub.S5225s20
