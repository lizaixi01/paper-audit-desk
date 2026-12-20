import Mathlib
import Audit.A3254
import Audit.A3254s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3254s4

open scoped BigOperators

theorem solution : Audit.A3254.claim_4 ↔ Audit.A3254s4.claim_1 := by
  unfold Audit.A3254.claim_4 Audit.A3254s4.claim_1
  unfold Audit.A3254.sumProdCard Audit.A3254.prodSumCard Audit.A3254s4.apbc Audit.A3254s4.abpc
  rfl

end Sub.S3254s4
