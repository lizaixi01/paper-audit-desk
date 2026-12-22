import Mathlib
import Audit.A1878

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9388

open Audit.A1878

theorem prove_claim_2 : claim_2 := by
  constructor
  · intro x
    simp [expectedOne, allBinaryRows, rankCoefficient]
  · intro x y
    simp [expectedTwo, expectedOne, allBinaryRows, rankCoefficient]
    ring

end Sub.S9388
