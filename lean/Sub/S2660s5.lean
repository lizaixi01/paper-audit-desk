import Mathlib
import Audit.A2660
import Audit.A2660s5

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2660s5

theorem solution : Audit.A2660.claim_5 ↔ Audit.A2660s5.claim_1 := by
  constructor
  · intro h
    have hcontra := h 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h76 : (7 : ℕ) = 6 := hcontra
    cases h76
  · intro h
    obtain ⟨_, h2⟩ := h
    intro n T _hn _hT hb1 hb2
    have heq := h2 n T hb1 hb2
    exact heq

end Sub.S2660s5
