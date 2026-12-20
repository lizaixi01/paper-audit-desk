import Mathlib
import Audit.A3633
import Audit.A3633s10

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3633s10

open scoped BigOperators

theorem solution : Audit.A3633.claim_10 ↔ Audit.A3633s10.claim_1 := by
  unfold Audit.A3633.claim_10 Audit.A3633s10.claim_1
  unfold Audit.A3633.DsubGm Audit.A3633.SubG Audit.A3633s10.cdp
  rfl

end Sub.S3633s10
