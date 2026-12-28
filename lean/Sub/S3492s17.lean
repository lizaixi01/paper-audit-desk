import Mathlib
import Audit.A3492
import Audit.A3492s17

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3492s17

theorem solution : Audit.A3492.claim_17 ↔ Audit.A3492s17.claim_1 := by
  constructor
  · intro h n
    obtain ⟨h₁, h₂, h₃⟩ := h n
    exact ⟨h₁, h₂, fun a b ha hb => (h₃ a b ha hb).1, fun a b ha hb => (h₃ a b ha hb).2⟩
  · intro h n
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h n
    exact ⟨h₁, h₂, fun a b ha hb => ⟨h₃ a b ha hb, h₄ a b ha hb⟩⟩

end Sub.S3492s17
