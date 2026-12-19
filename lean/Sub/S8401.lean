import Mathlib
import Audit.A1937

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8401

open Audit.A1937

-- Example following Theorem 1.7, arXiv 1902.09109v2.
-- The recurrence identity itself holds even when a = 1.
theorem prove_claim_2 : Audit.A1937.claim_2 := by
  intro a i _ _
  unfold firstRecurrence secondRecurrence leftIndex rightIndex
  rw [pow_add, mul_comm]

end Sub.S8401
