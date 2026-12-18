import Audit.A3504
import Audit.A3504s7

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3504s7

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3504.claim_7 ↔ Audit.A3504s7.claim_1 := by
  unfold Audit.A3504.claim_7 Audit.A3504s7.claim_1
  constructor
  · intro h Ω X iΩ iX μ hμ features A Y r s ell hX hA hY hPos hr hs hsRange hBound opp
    have both := h Ω X μ features A Y r s ell hX hA hY hPos hr hs hsRange hBound
    cases opp
    · exact both.1
    · exact both.2
  · intro h Ω X iΩ iX μ hμ features A Y r s ell hX hA hY hPos hr hs hsRange hBound
    exact ⟨h Ω X μ features A Y r s ell hX hA hY hPos hr hs hsRange hBound false,
      h Ω X μ features A Y r s ell hX hA hY hPos hr hs hsRange hBound true⟩

end Sub.S3504s7
