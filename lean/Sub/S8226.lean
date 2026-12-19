import Mathlib
import Audit.A1756

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8226

open Audit.A1756

-- Figure 3. The classes correspond to key 1, the gap, key 2 and
-- the right tail. Costs are scaled by 100 as in the supplied weights.
theorem compareCosts (ops : List Comparison)
    (h : (subproblemCosts ops).min? = some 20)
    (a : (equalityCosts ops 1).min? = some 20)
    (b : (equalityCosts ops 3).min? = some 27) : pictureProperty ops := by
  refine ⟨h.trans a.symm,⟨_,h⟩,?_⟩
  rw [h,b]
  decide

set_option maxRecDepth 4096 in
theorem prove_claim_1 : Audit.A1756.claim_1 := by
  constructor
  · apply compareCosts <;> decide
  · apply compareCosts <;> decide

end Sub.S8226
