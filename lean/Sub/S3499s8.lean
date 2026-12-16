import Mathlib
import Audit.A3499
import Audit.A3499s8

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3499s8

theorem solution : Audit.A3499.claim_8 ↔ Audit.A3499s8.claim_1 := by
  constructor
  · intro h8 α _ _ T P i _ _
    have hc := h8 [1] [1, 2, 2] 1 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    have hc1 : (2 : ℕ) = 3 := hc.1
    dsimp only
    constructor <;> omega
  · intro h1 T Pat i a nxt _ _ _ _ _
    have hc := h1 ℕ [] [1, 2, 2] 1 (by decide) (by decide)
    have hc2 : (1 : ℕ) = 0 := by
      simpa [Audit.A3499s8.saInterval, Audit.A3499s8.suffixArrayOf, Audit.A3499s8.bwtOf,
        Audit.A3499s8.bwtRank, Audit.A3499s8.cArray] using hc.2
    constructor <;> omega

end Sub.S3499s8
