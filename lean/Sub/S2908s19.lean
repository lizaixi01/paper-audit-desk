import Mathlib
import Audit.A2908
import Audit.A2908s19

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2908s19

private lemma y2_eq_s19_y2 (n k : ℕ) (lam : ℂ) (hlam : lam ≠ 0) :
    Audit.A2908.y2 n k lam = Audit.A2908s19.y2 n k lam := by
  rw [Audit.A2908.y2_eq_sum n k lam hlam]
  unfold Audit.A2908s19.y2
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]

theorem solution : Audit.A2908.claim_19 ↔ Audit.A2908s19.claim_1 := by
  constructor
  · intro h n k lam hk hlam
    have h1 := h n k lam hk hlam
    simp only [y2_eq_s19_y2 _ _ lam hlam] at h1
    exact h1
  · intro h n k lam hk hlam
    have h1 := h n k lam hk hlam
    simp only [← y2_eq_s19_y2 _ _ lam hlam] at h1
    exact h1

end Sub.S2908s19
