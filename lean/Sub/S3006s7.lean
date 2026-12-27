import Mathlib
import Audit.A3006
import Audit.A3006s7

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3006s7

open Audit.A3006
open Audit.A3006s7



theorem solution : Audit.A3006.claim_7 ↔ Audit.A3006s7.claim_1 := by
  constructor
  · intro h n k hk hn hb
    change n ^ 2 / 4 < gval n k
    rw [pow_two]
    exact h k n (by omega) hn hb
  · intro h k n hk hn hb
    change n * n / 4 < gval n k
    rw [← pow_two]
    exact h n k (by omega) hn hb

end Sub.S3006s7
