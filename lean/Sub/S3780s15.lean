import Mathlib
import Audit.A3780
import Audit.A3780s15

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3780s15

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3780.claim_15 ↔ Audit.A3780s15.claim_1 := by
  classical
  unfold Audit.A3780.claim_15 Audit.A3780s15.claim_1 Audit.A3780.maximumAt
    Audit.A3780.afterL Audit.A3780.layer2 Audit.A3780.restV Audit.A3780.closedN
    Audit.A3780.deg Audit.A3780.nb Audit.A3780.rootL
  simp only [Finset.mem_univ, true_and, true_implies, Nat.cast_add, Nat.cast_one]
  constructor
  · intro h V i j G hc delta w hd he lam hp
    subst delta
    exact h V G hc w lam hd hp
  · intro h V i j G hc w lam hd hp
    exact h (V:=V) G hc _ w hd rfl lam hp

end Sub.S3780s15
