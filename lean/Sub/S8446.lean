import Mathlib
import Audit.A1977

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8446

open Audit.A1977

-- The first component lists the edges of the intersection graph.
-- For each tree monomial the second component checks nonmembership
-- and all five one-variable multiples in the product ideal.
set_option maxRecDepth 8192 in
theorem prove_claim_1 : Audit.A1977.claim_1 := by
  constructor
  · rfl
  · decide +kernel

-- The connected vertex sets run through all sixteen masks. Comparing
-- in both directions removes repeated prime labels without sorting.
set_option maxRecDepth 8192 in
theorem prove_claim_2 : Audit.A1977.claim_2 := by
  constructor <;> decide +kernel

end Sub.S8446
