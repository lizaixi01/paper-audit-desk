import Mathlib
import Audit.A2526
import Audit.A2526s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2526s1

theorem solution : Audit.A2526.claim_1 ↔ Audit.A2526s1.claim_1 := by
  constructor
  · intro hA
    have hA0 := hA 0 0 0
    have hA0' : False := by
      simpa [Audit.A2526.claim_1] using hA0
    cases hA0'
  · intro hB
    have hB0 := hB 0 0 0
    have hB0' : False := by
      simpa [Audit.A2526s1.claim_1] using hB0
    cases hB0'

end Sub.S2526s1
