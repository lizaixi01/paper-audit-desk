import Mathlib
import Audit.A4030
import Audit.A4030s26

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4030s26

set_option maxHeartbeats 100000 in
theorem solution : Audit.A4030.claim_26 ↔ Audit.A4030s26.claim_1 := by
  constructor
  · intro h p a k hp ha hk
    have h' := h p a k hp (by omega) (by omega)
    constructor
    · simpa [Audit.A4030.rBlockS, Audit.A4030.rTermS] using h'.1
    · simpa [Audit.A4030.rBlockS, Audit.A4030.rTermS] using h'.2
  · intro h p a k hp ha hk
    have h' := h p a k hp (by omega) (by omega)
    constructor
    · simpa [Audit.A4030.rBlockS, Audit.A4030.rTermS] using h'.1
    · simpa [Audit.A4030.rBlockS, Audit.A4030.rTermS] using h'.2

end Sub.S4030s26
