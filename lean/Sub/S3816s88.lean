import Mathlib
import Audit.A3816
import Audit.A3816s88

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3816s88

open scoped BigOperators

theorem solution : Audit.A3816.claim_88 ↔ Audit.A3816s88.claim_1 := by
  unfold Audit.A3816.claim_88 Audit.A3816s88.claim_1
  unfold Audit.A3816.hlPrintedCliqueApproxThreshold
  constructor
  · intro h v ω l a hv hl hw hwv ha
    exact h v ω l a hv (by omega) hw hwv ha
  · intro h v ω l a hv hl hw hwv ha
    exact h v ω l a hv (by omega) hw hwv ha

end Sub.S3816s88
