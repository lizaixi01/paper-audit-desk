import Mathlib
import Audit.A2908
import Audit.A2908s20

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2908s20

private lemma y2_eq_y2num (n k : ℕ) (lam : ℂ) (hlam : lam ≠ 0) :
    Audit.A2908.y2 n k lam = Audit.A2908s20.y2num n k lam := by
  rw [Audit.A2908.y2_eq_sum n k lam hlam]
  unfold Audit.A2908s20.y2num
  push_cast
  rfl

theorem solution : Audit.A2908.claim_20 ↔ Audit.A2908s20.claim_1 := by
  constructor
  · intro h n k lam t hk
    by_cases hlam : lam = 0
    · subst hlam
      simp
    · have h20 := h n k lam t hk hlam
      rwa [y2_eq_y2num n k lam hlam, y2_eq_y2num n (k - 1) lam hlam] at h20
  · intro h n k lam t hk hlam
    have h1 := h n k lam t hk
    rwa [← y2_eq_y2num n k lam hlam, ← y2_eq_y2num n (k - 1) lam hlam] at h1

end Sub.S2908s20
