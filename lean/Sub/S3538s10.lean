import Mathlib
import Audit.A3538
import Audit.A3538s10

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3538s10

theorem solution : Audit.A3538.claim_10 ↔ Audit.A3538s10.claim_1 := by
  unfold Audit.A3538.claim_10 Audit.A3538s10.claim_1
  constructor
  · intro h n hn
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = (k : ℤ) := ⟨n.toNat, by omega⟩
    have hk : 2 ≤ k := by exact_mod_cast hn
    have h1 := h k hk
    have e_pow : (10 : ℝ) ^ ((k : ℤ) - 1) = (10 : ℝ) ^ ((k : ℝ) - 1) := by
      rw [← Real.rpow_intCast (10 : ℝ) ((k : ℤ) - 1)]
      congr 1
      push_cast
      ring
    rw [e_pow]
    push_cast
    exact h1
  · intro h n hn
    have hn1 : (2 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
    have h1 := h (n : ℤ) hn1
    have e_pow : (10 : ℝ) ^ ((n : ℤ) - 1) = (10 : ℝ) ^ ((n : ℝ) - 1) := by
      rw [← Real.rpow_intCast (10 : ℝ) ((n : ℤ) - 1)]
      congr 1
      push_cast
      ring
    rw [e_pow] at h1
    push_cast at h1
    exact h1

end Sub.S3538s10
