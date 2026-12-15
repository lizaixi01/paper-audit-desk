import Mathlib
import Audit.A3538
import Audit.A3538s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3538s4

theorem solution : Audit.A3538.claim_4 ↔ Audit.A3538s4.claim_1 := by
  have hlen (k : ℕ) (hk : 1 ≤ k) : Audit.A3538.decLen k = Audit.A3538s4.L k := by
    simpa [Audit.A3538.decLen, Audit.A3538s4.L, show k ≠ 0 by omega] using
      (Nat.length_digits 10 k (by omega) (by omega))
  constructor
  · intro h m n hm hn
    have hmn : 1 ≤ m * n := by
      simpa using Nat.mul_le_mul hm hn
    have key := h m n hm hn
    rw [hlen m hm, hlen n hn, hlen (m * n) hmn] at key
    exact key
  · intro h m n hm hn
    have hmn : 1 ≤ m * n := by
      simpa using Nat.mul_le_mul hm hn
    have key := h m n hm hn
    rw [← hlen m hm, ← hlen n hn, ← hlen (m * n) hmn] at key
    exact key

end Sub.S3538s4
