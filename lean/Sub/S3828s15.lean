import Mathlib
import Audit.A3828
import Audit.A3828s15

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3828s15

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3828.claim_15 ↔ Audit.A3828s15.claim_1 := by
  constructor
  · intro h d e hd he W hn hs n hpos x
    exact h d e hd he ⟨W,hn,hs⟩ n hpos x
  · intro h d e hd he N n hpos x
    exact h d e hd he N.entry N.nonnegative N.row_sum n hpos x

end Sub.S3828s15
