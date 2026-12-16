import Mathlib
import Audit.A3006
import Audit.A3006s10

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3006s10

theorem solution : Audit.A3006.claim_10 ↔ Audit.A3006s10.claim_1 := by
  constructor
  · intro h n k hk hn
    have hi := h k n hk hn
    simpa only [Audit.A3006.h1val, Audit.A3006.fl4,
      Audit.A3006s10.h1, pow_two] using hi
  · intro h k n hk hn
    have hi := h n k hk hn
    simpa only [Audit.A3006.h1val, Audit.A3006.fl4,
      Audit.A3006s10.h1, pow_two] using hi

end Sub.S3006s10
