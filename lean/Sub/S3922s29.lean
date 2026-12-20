import Mathlib
import Audit.A3922
import Audit.A3922s29

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3922s29

open scoped BigOperators

theorem solution : Audit.A3922.claim_29 ↔ Audit.A3922s29.claim_1 := by
  unfold Audit.A3922.claim_29 Audit.A3922s29.claim_1
  unfold Audit.A3922.sliceIntS Audit.A3922.sliceS Audit.A3922.rTermS Audit.A3922.intBinomS Audit.A3922s29.S Audit.A3922s29.r1 Audit.A3922s29.binom
  rfl

end Sub.S3922s29
