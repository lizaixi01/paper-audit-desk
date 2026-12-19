import Mathlib
import Audit.A1876

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8060

-- The two coordinates are recovered by quotient and remainder.
theorem prove_claim_1 : Audit.A1876.claim_1 := by
  intro m n
  refine ⟨finProdFinEquiv,?_⟩
  intro a b
  change b.val+n*a.val=n*a.val+b.val
  exact Nat.add_comm _ _

end Sub.S8060
