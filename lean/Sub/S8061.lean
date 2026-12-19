import Mathlib
import Audit.A1988

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8061

-- Only the two printed endpoint indices are at issue here.
theorem prove_claim_2 : Audit.A1988.claim_2 := by
  intro r i hr hi
  change 2*r-i ≤ 2*r ∧ 1+i ≤ 2*r
  omega

end Sub.S8061
