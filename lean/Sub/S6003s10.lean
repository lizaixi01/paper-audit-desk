import Mathlib
import Audit.A6003
import Audit.A6003s10

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6003s10

set_option maxHeartbeats 100000 in
theorem solution : Audit.A6003.claim_10 ↔ Audit.A6003s10.claim_1 := by
  constructor
  · intro h p m hp N
    exact h p (m + 1) hp N
  · intro h p n hp N
    cases n with
    | zero =>
      ext i j
      exact Fin.elim0 i
    | succ m =>
      exact h p m hp N

end Sub.S6003s10
