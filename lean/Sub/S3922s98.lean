import Mathlib
import Audit.A3922
import Audit.A3922s98

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3922s98

theorem solution : Audit.A3922.claim_98 ↔ Audit.A3922s98.claim_1 := by
  constructor
  · intro h98
    have h3 := h98 (ZMod 3) 0
    have hsym := h3 0 (by decide)
    have e0 : Audit.A3922.numS (0 + 1) (0 : ZMod 3) (Audit.A3922.nzS (ZMod 3)) = 0 := by decide
    have e1 : Audit.A3922.numS (Fintype.card (ZMod 3) - 2 - 0 + 1) (0 : ZMod 3) (Audit.A3922.nzS (ZMod 3)) = 1 := by decide
    have h01 : (0 : ℕ) = 1 := e0.symm.trans (hsym.trans e1)
    cases h01
  · intro h1
    have h2 := (h1 (ZMod 2)).2
    have hsum : (∑ a : {x : ZMod 2 // x ≠ 0}, (a : ZMod 2)) = 1 := by decide
    have hne : (1 : ZMod 2) ≠ 0 := by decide
    rw [hsum] at h2
    cases hne h2

end Sub.S3922s98
