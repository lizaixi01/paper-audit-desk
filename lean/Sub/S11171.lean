import Audit.A11130
import Audit.A11130s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11171

theorem solution : Audit.A11130.claim_2 ↔ Audit.A11130s2.claim_1 := by
  constructor
  · intro h G _ _ r d hp hd e
    refine (h G r d e hp hd).trans (or_congr_right ?_)
    exact ⟨fun a => a.2, fun ⟨i, hi, he⟩ => ⟨by omega, i, hi, he⟩⟩
  · intro h G _ _ r d e hp hd
    refine (h G r d hp hd e).trans (or_congr_right ?_)
    exact ⟨fun ⟨i, hi, he⟩ => ⟨by omega, i, hi, he⟩, fun a => a.2⟩

end Sub.S11171
