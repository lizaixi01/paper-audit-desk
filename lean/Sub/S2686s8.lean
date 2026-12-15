import Mathlib
import Audit.A2686
import Audit.A2686s8

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2686s8

theorem solution : Audit.A2686.claim_8 ↔ Audit.A2686s8.claim_1 := by
  constructor
  · intro h N hN
    obtain ⟨q, hq, h1, h2⟩ := h N (Nat.pos_iff_ne_zero.mp hN)
    exact ⟨q, hq, h1, h2⟩
  · intro h N hN
    obtain ⟨q, hq, h1, h2⟩ := h N (Nat.pos_iff_ne_zero.mpr hN)
    exact ⟨q, hq, h1, h2⟩

end Sub.S2686s8
