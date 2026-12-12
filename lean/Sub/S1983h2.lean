import Mathlib
import Audit.A1983

set_option autoImplicit false

namespace Sub.S1983h2

theorem solution : ¬ Audit.A1983.claim_2 := by
  intro h
  unfold Audit.A1983.claim_2 Audit.A1983.reach at h
  have h2 := h.2.2.2.2 rfl
  omega

end Sub.S1983h2
