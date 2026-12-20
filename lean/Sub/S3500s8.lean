import Mathlib
import Audit.A3500
import Audit.A3500s8

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3500s8

open scoped BigOperators

theorem solution : Audit.A3500.claim_8 ↔ Audit.A3500s8.claim_1 := by
  unfold Audit.A3500.claim_8 Audit.A3500s8.claim_1
  simp only [Audit.A3500.diffSet, Audit.A3500s8.difference, Finset.symmDiff_def]

end Sub.S3500s8
