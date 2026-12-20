import Mathlib
import Audit.A3636
import Audit.A3636s39

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3636s39

open scoped BigOperators

theorem solution : Audit.A3636.claim_39 ↔ Audit.A3636s39.claim_1 := by
  unfold Audit.A3636.claim_39 Audit.A3636s39.claim_1
  simp only [Audit.A3636.sgGraph, Audit.A3636.sgEntry, Audit.A3636.sgSign,
    Audit.A3636.sgCycle, Audit.A3636.sgProd, Audit.A3636s39.signedAdj, Audit.A3636s39.cycle, Nat.even_iff]

end Sub.S3636s39
