import Mathlib
import Audit.A3722

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9353

theorem refute_claim_15 : ¬ Audit.A3722.claim_15 := by
  intro h
  have h2 := h.2.1
  exact (by decide :
    ¬ ((Audit.A3722.ia2Step 6).getD (10 - 1) (0, 0) =
      Audit.A3722.shiftInterval
        ((Audit.A3722.ia2Step 6).getD (2 ^ 1 - 1) (0, 0)) (2 ^ 14))) h2

end Sub.S9353
