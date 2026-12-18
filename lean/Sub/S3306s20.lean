import Mathlib
import Audit.A3306
import Audit.A3306s20

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3306s20

set_option maxHeartbeats 100000 in
theorem sameW (n : ℕ) : Audit.A3306.W n = Audit.A3306s20.W n := by
  have he : Audit.A3306.denL 3 Audit.A3306.unrestrictedL =
      PowerSeries.mk (fun k : ℕ => (1 : ℚ) / (Nat.factorial (3 * k) : ℚ)) := by
    ext k
    rw [Audit.A3306.denL, PowerSeries.coeff_mk, PowerSeries.coeff_mk, Audit.A3306.acceptL, Audit.A3306.unrestrictedL, if_pos (Or.inr rfl)]
    rfl
  unfold Audit.A3306.W Audit.A3306.fullL Audit.A3306s20.W
  by_cases hn : 3 ∣ n
  · rw [if_pos hn, if_pos hn]
    unfold Audit.A3306.intL Audit.A3306.valL Audit.A3306.coeffL
    rw [he, Nat.mul_comm 3 (n / 3), Nat.div_mul_cancel hn]
  · rw [if_neg hn, if_neg hn]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3306.claim_20 ↔ Audit.A3306s20.claim_1 := by
  unfold Audit.A3306.claim_20 Audit.A3306s20.claim_1
  constructor
  · intro h n hn
    rw [← sameW]
    have hsum : (∑ k ∈ Finset.range (3*n+2), ((9*n+3).choose (3*k) : ℤ) * Audit.A3306s20.W (3*k)) =
        ∑ k ∈ Finset.range (3*n+2), ((9*n+3).choose (3*k) : ℤ) * Audit.A3306.W (3*k) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [sameW]
    rw [hsum]
    exact h n hn
  · intro h n hn
    rw [sameW]
    have hsum : (∑ k ∈ Finset.range (3*n+2), ((9*n+3).choose (3*k) : ℤ) * Audit.A3306.W (3*k)) =
        ∑ k ∈ Finset.range (3*n+2), ((9*n+3).choose (3*k) : ℤ) * Audit.A3306s20.W (3*k) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [sameW]
    rw [hsum]
    exact h n hn

end Sub.S3306s20
