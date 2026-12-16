import Mathlib.Algebra.Group.Subgroup.Finite
import Audit.A4832
import Audit.A4832s10

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4857

theorem solution : Audit.A4832.claim_10 ↔ Audit.A4832s10.claim_1 := by
  constructor
  · intro h G gg fg H ht hc
    obtain ⟨h₁, h₂⟩ := h G H ht hc
    exact ⟨h₁, fun hx => H.normalCore.one_lt_card_iff_ne_bot.mpr (h₂ hx)⟩
  · intro h G gg fg H ht hc
    obtain ⟨h₁, h₂⟩ := h G H ht hc
    exact ⟨h₁, fun hx => H.normalCore.one_lt_card_iff_ne_bot.mp (h₂ hx)⟩

end Sub.S4857
