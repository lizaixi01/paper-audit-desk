import Mathlib
import Audit.A2532
import Audit.A2532s1

set_option autoImplicit false

namespace Sub.S2532s1

theorem solution : Audit.A2532.claim_1 ↔ Audit.A2532s1.claim_1 := by
  constructor
  · intro h
    exact absurd h Audit.A2532.refute_claim_1
  · intro h
    exfalso
    have h0 := (h 0 1 1 (Nat.le_refl 1)).1
    simp at h0

end Sub.S2532s1
