import Mathlib
import Audit.A3818
import Audit.A3818s15

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3818s15

open scoped BigOperators

theorem solution : Audit.A3818.claim_15 ↔ Audit.A3818s15.claim_1 := by
  unfold Audit.A3818.claim_15 Audit.A3818s15.claim_1
  unfold Audit.A3818.haahCodeZeroPrintedBasis Audit.A3818.haahWordBits Audit.A3818.haahBitField Audit.A3818s15.pauliWords
  rfl

end Sub.S3818s15
