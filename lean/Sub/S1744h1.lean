import Mathlib
import Audit.A1744

set_option autoImplicit false

namespace Sub.S1744h1

theorem solution : ¬ Audit.A1744.claim_1 := by
  intro h
  unfold Audit.A1744.claim_1 at h
  specialize h 1 0 1 [2] [2] (by decide) rfl rfl [[2, 1], [2, 0], [0, 2]] (by decide) (by decide)
  exact absurd h.1 (by decide)

end Sub.S1744h1
