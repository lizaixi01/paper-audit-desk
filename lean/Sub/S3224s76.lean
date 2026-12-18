import Mathlib
import Audit.A3224
import Audit.A3224s76

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3224s76

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3224.claim_76 ↔ Audit.A3224s76.claim_1 := by
  unfold Audit.A3224.claim_76 Audit.A3224s76.claim_1 Audit.A3224.rgE
  constructor
  · intro h n k hn hk hbound hmin
    apply h n k hn hk hbound
    intro i hi hik
    exact lt_of_not_ge (fun hle => (not_le_of_gt hik) (hmin i hi hle))
  · intro h n k hn hk hbound hmin
    apply h n k hn hk hbound
    intro i hi hin
    exact le_of_not_gt (fun hik => (not_le_of_gt (hmin i hi hik)) hin)

end Sub.S3224s76
