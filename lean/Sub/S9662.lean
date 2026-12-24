import Mathlib
import Audit.A7309

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9662

theorem refute_claim_1 : ¬ Audit.A7309.claim_1 := by
  intro h
  have h1 := h 0 0 0 1 0
  exact absurd h1 (by decide)

end Sub.S9662
