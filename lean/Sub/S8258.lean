import Mathlib
import Audit.A1930

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8258

open Audit.A1930

-- Examples 3 and 4 use the direct edge rule and all rotations
-- of the eight listed representatives.
theorem prove_claim_1 : Audit.A1930.claim_1 := by
  unfold Audit.A1930.claim_1
  decide

theorem prove_claim_2 : Audit.A1930.claim_2 := by
  unfold Audit.A1930.claim_2
  decide

end Sub.S8258
